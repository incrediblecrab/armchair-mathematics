```python
from pathlib import Path
import re
import shutil
import zipfile

cwd = Path.cwd()
roots = [cwd] if cwd not in (Path(cwd.anchor), Path.home()) else []
data = Path("/mnt/data")
if data.is_dir() and not any(data.is_relative_to(r) for r in roots):
    roots.append(data)

def relevant(name):
    s = name.lower()
    return ("palt" in s and "ref" in s
            and {"8", "4", "24"} <= set(re.findall(r"\d+", s)))

hits = []
for root in roots:
    for p in root.rglob("*"):
        if not p.is_file() or p.is_symlink():
            continue
        name = p.relative_to(root).as_posix()
        if relevant(name):
            hits.append(str(p))
            if p.stat().st_size <= 1024:
                print("Candidate file:", name, repr(p.read_bytes()))
        elif p.suffix.lower() == ".zip" and zipfile.is_zipfile(p):
            with zipfile.ZipFile(p) as z:
                for entry in z.infolist():
                    if relevant(entry.filename) and not entry.is_dir():
                        hits.append(f"{p}!{entry.filename}")
                        if entry.file_size <= 1024:
                            print("Candidate archive member:", entry.filename,
                                  repr(z.read(entry)))
    print("Supplementary-data directories:",
          [str(p) for key in ("parsed_graphs", "kissat_output", "ref-dih-ram-num*")
           for p in root.rglob(key) if p.is_dir()][:12])

print("Matching witness or solver files:", hits[:20])
print("Kissat executable:", shutil.which("kissat"))
```
