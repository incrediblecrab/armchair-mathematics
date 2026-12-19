```python
from pathlib import Path
from importlib.util import find_spec
from shutil import which
import os

root = Path.cwd().resolve()
docs = []
if root not in {Path("/"), Path("/tmp").resolve(), Path.home().resolve()}:
    for folder, dirs, names in os.walk(root, followlinks=False):
        base = Path(folder)
        dirs[:] = [d for d in dirs if not d.startswith(".")
                   and d not in {"node_modules", "venv", "__pycache__", "site-packages"}
                   and not (base / d).is_symlink()]
        for name in names:
            low = name.lower()
            if (low.endswith((".pdf", ".tex", ".tar", ".tar.gz", ".tgz", ".zip",
                              ".txt", ".html", ".md"))
                    or any(s in low for s in ("2612.01028", "2612_01028", "yao"))):
                p = base / name
                if not p.is_symlink() and p.is_file():
                    docs.append(p.relative_to(root))
print("Local document candidates:", len(docs))
for p in sorted(docs, key=lambda p: ("2612" not in str(p), str(p)))[:100]:
    print(p)
print("PDF extractors:", {"pdftotext": bool(which("pdftotext")),
                          "pymupdf": bool(find_spec("pymupdf")),
                          "pypdf": bool(find_spec("pypdf"))})
```
