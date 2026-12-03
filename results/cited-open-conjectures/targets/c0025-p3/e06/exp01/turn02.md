```python
from pathlib import Path
import gzip
import re
import sys
import sysconfig
from importlib.metadata import distributions

# CTblLib's ordinary table filenames can start with "cto", not "ctbo".
# Some installations ship the data without the GAP executable.
roots = [Path.cwd()]
for base in {Path("/usr"), Path("/usr/local"), Path("/opt/homebrew"), Path(sys.prefix)}:
    for pattern in ("share/gap*", "lib/gap*", "share/sagemath*", "share/sage",
                    "share/ctbllib*", "share/julia"):
        roots.extend(base.glob(pattern))
for dist in distributions():
    name = dist.metadata.get("Name", "").lower()
    if any(s in name for s in ("sage", "libgap", "ctbllib", "sporadic", "atlasrep", "mmgroup")):
        print("relevant distribution:", name)
        for f in dist.files or []:
            if re.search(r'(ct[bo].*\.tbl|ctbllib|sporad|thompson|lyons)', f.name, re.I):
                print("data candidate:", dist.locate_file(f))

tables = set()
for root in set(roots):
    if root.is_dir():
        for pat in ("**/cto*.tbl*", "**/ctb*.tbl*", "**/ctprimar.tbl*"):
            tables.update(root.glob(pat))
print("ordinary table files:", len(tables))
for path in sorted(tables):
    if not path.is_file():
        continue
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt", encoding="latin1") as f:
        text = f.read()
    for name in ("Th", "Ly"):
        m = re.search(r'\bMOT\s*\(\s*"' + name + r'"\s*,', text, re.I)
        if m:
            print("TABLE HEADER", name, path)
            print(text[m.start():m.start()+3200])

for path in Path("/var/cache/apt/archives").glob("gap-character-tables*.deb"):
    print("CTblLib Debian archive:", path)
for path in Path.cwd().glob("*"):
    if re.search(r'(atlas|character|ctbl|sporadic|thompson|lyons|\.tbl|\.gap)', path.name, re.I):
        print("workspace data candidate:", path.name)
```
