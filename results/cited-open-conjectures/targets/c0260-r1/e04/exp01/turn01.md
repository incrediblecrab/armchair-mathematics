```python
from pathlib import Path
import os
import re
import shutil
import stat

# Look for offline primary sources, not just another paper citing them.
cwd = Path.cwd()
broad = {Path("/"), Path.home(), Path("/tmp"), Path("/private/tmp"), Path("/mnt")}
roots = ([cwd / d for d in ("papers", "references", "input") if (cwd / d).is_dir()]
         if cwd in broad else [cwd])
extensions = (".pdf", ".tex", ".txt", ".bib", ".xml", ".html", ".jsonl",
              ".tar", ".tar.gz", ".tgz", ".zip")
identifiers = re.compile(
    r"2402[._-]18353|2611[._-]22254|subcubic|packing.edge|strong.edge|"
    r"santana|gastineau|atminas|liu.{0,8}yu", re.I)
found = []
for root in roots:
    if root.is_symlink():
        continue
    for folder, dirs, names in os.walk(root, followlinks=False):
        folder = Path(folder)
        dirs[:] = sorted(d for d in dirs if not d.startswith(".")
                         and d not in {"node_modules", "__pycache__", "venv", "site-packages"}
                         and not (folder / d).is_symlink()
                         and len(folder.relative_to(root).parts) < 5)
        for name in sorted(names):
            p = folder / name
            if (not name.startswith(".") and name.lower().endswith(extensions)
                    and stat.S_ISREG(p.lstat().st_mode)):
                found.append(p.relative_to(cwd))
found.sort(key=lambda p: (not bool(identifiers.search(str(p))), str(p)))
print("Local documents/archives:", len(found))
for p in found[:60]:
    print(p)
print("PDF text extractor:", bool(shutil.which("pdftotext")))
```
