```python
from pathlib import Path

root = Path.cwd()
files = sorted(p for p in root.iterdir() if not p.name.startswith("."))
print("Working-directory entries:", [p.name for p in files[:80]])
for p in files:
    if p.is_file() and p.suffix.lower() in {".py", ".txt", ".json", ".md"} and p.stat().st_size <= 2_000_000:
        lines = p.read_text(errors="replace").splitlines()
        hits = [i for i, s in enumerate(lines) if any(k in s.lower() for k in ("v33", "gap mode", "two-pole", "two_pole"))]
        if hits:
            print(p.name, [(i + 1, lines[i][:240]) for i in hits[:12]])
```
