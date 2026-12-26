#!/usr/bin/env python3
"""Scan all shipped Lean sources for forbidden constructs and check the comparator files.

This is a scan of the sources. The proof check is the kernel replay of the comparators.
The only allowed proof holes are the exact Challenge theorems in the theorem manifest.
No build is needed. Exit status: 0 PASS, 1 FAIL.
"""
import argparse
import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
from checks import manifest, require, sources, validate_comparators

ROOT = Path(__file__).resolve().parents[1]


def check(root):
    groups = manifest(root)
    code = sources(root, groups)
    configs = validate_comparators(root, groups, code)
    return len(code), configs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--groups", action="store_true", help="print comparator groups as JSON")
    parser.add_argument("--prepare-comparators", nargs="+", metavar="ARG",
                        help="write validated configs: DIRECTORY TOOLCHAIN_PREFIX [GROUP ...]")
    args = parser.parse_args()
    try:
        if args.groups:
            print(json.dumps(list(manifest(ROOT))))
            return 0
        count, configs = check(ROOT)
        if args.prepare_comparators:
            directory, prefix, *groups = args.prepare_comparators
            require(all(g in configs for g in groups), "unknown comparator group")
            require(len(groups) == len(set(groups)), "duplicate comparator group")
            selected = groups or list(configs)
            for group in selected:
                config = configs[group].copy()
                del config["enable_nanoda"]
                config["external_kernels"] = {
                    "nanoda": [f"{prefix}/bin/nanoda_bin"],
                    "con-ron": [f"{prefix}/bin/con-ron"],
                }
                (Path(directory) / f"{group}.json").write_text(json.dumps(config), encoding="utf-8")
            (Path(directory) / "groups").write_text("\n".join(selected) + "\n", encoding="utf-8")
        print(f"check-sources: PASS ({count} files)")
        return 0
    except (ValueError, OSError, TypeError, KeyError) as error:
        print(f"FAIL {error}")
        print("check-sources: FAIL")
        return 1


if __name__ == "__main__":
    sys.exit(main())
