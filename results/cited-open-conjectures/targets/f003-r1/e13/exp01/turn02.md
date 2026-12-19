```python
import os
import re
import shutil
import sys
import sysconfig
from pathlib import Path
from ctypes.util import find_library
from importlib.metadata import distributions

for cmd in ("gap", "gap.sh", "gap4", "sage", "magma", "WolframKernel", "julia", "locate"):
    if path := shutil.which(cmd):
        print("EXECUTABLE", cmd, path)
for lib in ("gap", "libgap"):
    if path := find_library(lib):
        print("LIBRARY", lib, path)

pkg = re.compile(r"gap|sagemath|libbraiding|sporadic|atlasrep|ctbllib|mmgroup|oscar|janko", re.I)
for dist in distributions():
    name = dist.metadata.get("Name") or ""
    if pkg.search(name):
        print("PACKAGE", name, dist.version, dist.locate_file(""))

# Look in the workspace and software installations, not other users' homes.
roots = [Path(p) for p in ("/usr/share", "/usr/lib", "/usr/lib64",
                            "/usr/local/share", "/usr/local/lib", "/opt")]
roots += [Path(sysconfig.get_path(k)) for k in ("purelib", "platlib")]
cwd = Path.cwd().resolve()
if cwd != Path(cwd.anchor) and cwd != Path.home().resolve():
    roots.append(cwd)
roots = sorted({r.resolve() for r in roots if r.is_dir()}, key=lambda p: len(p.parts))
chosen = []
for r in roots:
    if not any(r.is_relative_to(parent) for parent in chosen):
        chosen.append(r)

table = re.compile(
    r"ctbllib|atlasrep|ctosp|ctprim|ctlist|ctoline|ctomaxi|"
    r"charactertable[s._-]|charactertablelibrary|"
    r"(?:^|[-_.])sporadic(?:$|[-_.])|"
    r"^(?:j3(?:[._]2)?|j4|fi23|ru)(?:$|[._-]|g[0-9])|"
    r"jankogroup|rudvalis|fischer23|"
    r"^(?:libgap(?:[-.]|$)|gap(?:$|[.-][0-9]|\.sh$)|sage-gap$)|"
    r"gap-(?:character-tables|atlasrep|core|libs).*\.deb$", re.I
)
skip = {".git", "__pycache__", "proc", "sys", "dev", "home", "Users",
        "session-state", ".ssh", ".gnupg"}
matches = set()
for r in chosen:
    for folder, dirs, files in os.walk(r, followlinks=False):
        dirs[:] = [d for d in dirs if d not in skip]
        for name in dirs + files:
            if table.search(name):
                matches.add(str(Path(folder) / name))
print("INSTALLATION/WORKSPACE MATCHES", len(matches))
for path in sorted(matches)[:120]:
    print(path)
```
