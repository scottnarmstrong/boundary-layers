"""The running example of most pictures: a square array of soft bumps, and boundary data with the same periods."""
import os
import numpy as np
from multiprocessing import Pool
from layers import Layer, Medium, TWO_PI, direction


def a(y1, y2):
    """The coefficient. Its homogenized matrix is the identity."""
    return np.exp(np.cos(TWO_PI * y1) + np.cos(TWO_PI * y2))


def g(y1, y2):
    """The boundary data."""
    return np.sin(TWO_PI * y1) + np.sin(TWO_PI * y2) + np.sin(TWO_PI * (y1 + y2))


medium = Medium(a, K=6)
ghat = medium.coefficients(g)
OFFSET = 1e-7 * np.sqrt(2)                      # keeps the computed directions off the rational ones


def datum_at(angle):
    return Layer(medium, direction(angle + OFFSET)).tail(ghat)


def workers(n):
    """The number of processes: at most n, the number of cores, and the environment variable WORKERS."""
    return min(n, os.cpu_count(), int(os.environ.get("WORKERS", n)))


def homogenized_datum(angles, processes=16):
    """The homogenized datum at the points of the unit circle with these angles."""
    with Pool(workers(processes)) as p:
        return np.array(p.map(datum_at, angles, chunksize=8))


def cached(name, compute):
    """The array computed by `compute`, kept in the file cache/NAME.npy for the next run."""
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cache", name + ".npy")
    if not os.path.exists(path):
        os.makedirs(os.path.dirname(path), exist_ok=True)
        np.save(path, compute())
    return np.load(path)
