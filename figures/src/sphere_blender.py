"""Renders a triangulated surface with vertex colors. It is called by sphere.py with the arguments

    blender -b -t THREADS -P sphere_blender.py -- MESH.ply SETTINGS.json

The settings: the size of the picture in pixels, the number of samples, the camera (an orthonormal frame: right, up, front, the
middle and the width of the picture in units of the radius), the material, the lights, and a list of (file, angle), one picture for each angle of
the surface, which turns about AXIS. A picture is written as an array of 4 x 32 bit floating point numbers per pixel, from the bottom
to the top: the linear colors, multiplied by the transparency, and the transparency."""
import array
import json
import os
import sys
from math import radians
import bpy
from mathutils import Matrix, Vector

mesh, settings = sys.argv[sys.argv.index("--") + 1:]
s = json.load(open(settings))

bpy.ops.wm.read_factory_settings(use_empty=True)
bpy.ops.preferences.addon_enable(module="cycles")
scene = bpy.context.scene
scene.render.engine = "CYCLES"
scene.cycles.device = "CPU"
scene.cycles.samples = s["samples"]
scene.cycles.use_denoising = False
scene.cycles.use_adaptive_sampling = False
scene.cycles.max_bounces = 3
scene.cycles.filter_width = 1.5
scene.cycles.seed = 1
scene.render.film_transparent = True
scene.render.use_persistent_data = True
scene.render.resolution_x, scene.render.resolution_y = s["size"]
scene.render.resolution_percentage = 100
scene.render.image_settings.file_format = "OPEN_EXR"
scene.render.image_settings.color_mode = "RGBA"
scene.render.image_settings.color_depth = "32"

bpy.ops.wm.ply_import(filepath=mesh, import_colors="LINEAR", forward_axis="Y", up_axis="Z")
ball = bpy.context.selected_objects[0]
ball.data.polygons.foreach_set("use_smooth", [True] * len(ball.data.polygons))

material = bpy.data.materials.new("relief")
material.use_nodes = True
nodes, links = material.node_tree.nodes, material.node_tree.links
principled = next(q for q in nodes if q.type == "BSDF_PRINCIPLED")
color = nodes.new("ShaderNodeVertexColor")
color.layer_name = ball.data.color_attributes[0].name
links.new(color.outputs["Color"], principled.inputs["Base Color"])
principled.inputs["Roughness"].default_value = s["roughness"]
principled.inputs["Specular IOR Level"].default_value = s["specular"]
ball.data.materials.clear()
ball.data.materials.append(material)

right, up, front = (Vector(v) for v in s["frame"])
frame = Matrix((right, up, front)).transposed().to_4x4()

camera = bpy.data.cameras.new("camera")
camera.type = "ORTHO"
camera.ortho_scale = s["width"]
eye = bpy.data.objects.new("camera", camera)
eye.matrix_world = Matrix.Translation(5 * front + s["middle"][0] * right + s["middle"][1] * up) @ frame
scene.collection.objects.link(eye)
scene.camera = eye

world = bpy.data.worlds.new("world")
world.use_nodes = True
world.node_tree.nodes["Background"].inputs[0].default_value = (1, 1, 1, 1)
world.node_tree.nodes["Background"].inputs[1].default_value = s["ambient"]
scene.world = world
for x, y, z, energy, size in s["lights"]:                     # in the frame of the camera
    light = bpy.data.lights.new("light", "AREA")
    light.energy, light.size = energy, size
    lamp = bpy.data.objects.new("light", light)
    p = x * right + y * up + z * front
    lamp.location = p
    lamp.rotation_euler = (-p).to_track_quat("-Z", "Y").to_euler()
    scene.collection.objects.link(lamp)

axis = Vector(s.get("axis", (0, 0, 1)))
for name, angle in s["frames"]:
    ball.matrix_world = Matrix.Rotation(radians(angle), 4, axis)
    scene.render.filepath = name + ".exr"
    bpy.ops.render.render(write_still=True)
    image = bpy.data.images.load(name + ".exr")
    pixels = array.array("f", [0]) * len(image.pixels)
    image.pixels.foreach_get(pixels)
    with open(name, "wb") as o:
        pixels.tofile(o)
    bpy.data.images.remove(image)
    os.remove(name + ".exr")
