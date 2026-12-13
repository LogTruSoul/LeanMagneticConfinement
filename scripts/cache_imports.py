"""Prefetch the public Mathlib cache for the given packages' Lean imports."""

import argparse
import os
from pathlib import Path
import re
import subprocess


IMPORT = re.compile(r'^(?:(?:public|private|meta)\s+)*import[ \t]+([^\n]+)', re.M)


def dependencies(roots):
    modules = set()
    for root in roots:
        paths = list(root.glob('*.lean'))
        for directory in ('GarrenBoozer', 'MagneticConfinement'):
            paths.extend((root / directory).rglob('*.lean'))
        for path in paths:
            content = path.read_text(encoding='utf-8-sig')
            for line in IMPORT.findall(content):
                modules.update(item for item in line.split('--', 1)[0].split()
                               if item.startswith('Mathlib.') or item == 'Mathlib')
    return sorted(modules)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('package', nargs='+', type=Path, help='Package to build, optionally followed by more Lean source roots.')
    parser.add_argument('--list', action='store_true', help='Print the module names without fetching.')
    options = parser.parse_args()
    roots = [root.resolve() for root in options.package]
    for root in roots:
        if not (root / 'lake-manifest.json').is_file():
            parser.error(f'No pinned Lake package at {root}')
    imports = dependencies(roots)
    if not imports:
        parser.error('No Mathlib imports found.')
    if options.list:
        print('\n'.join(imports))
    else:
        environment = dict(os.environ, MATHLIB_NO_CACHE_ON_UPDATE='1')
        subprocess.run(['lake', 'exe', 'cache', 'get', *imports], cwd=roots[0], env=environment, check=True)


if __name__ == '__main__':
    main()
