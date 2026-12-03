```python
from pathlib import Path

# Look for sector definitions and word lists before assigning meanings to sector IDs.
names = ("sector", "rung", "quad", "word", "represent", "transfer", "unresolved", "necklace")
root = Path.cwd()
local = [p for p in root.iterdir() if not p.name.startswith(".")]
print("Top-level inputs:", sorted(p.name for p in local)[:100])
for p in sorted(local):
    if p.is_dir() and not p.is_symlink() and (p.name.lower() in {"data", "inputs", "artifacts", "files"} or
                                               any(s in p.name.lower() for s in names)):
        print(p.name, sorted(q.name for q in p.iterdir() if not q.name.startswith("."))[:100])
print("Preloaded sector data:", sorted(k for k in globals() if not k.startswith("_") and
                                       any(s in k.lower() for s in names)))
```
