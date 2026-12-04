```python
from pathlib import Path
import os
import re
import shutil

root = Path.cwd()
symbols = (
    "U_covers", "collapse_of_covers", "U_mem_VNP", "U_vp_iff_eq",
    "P_iff_U_hard", "conditional_P_iff_finiteObstructions",
    "sum_plugBits_eq_support_sum",
)
decl = re.compile(
    r"(?m)^[ \t]*(?:(?:private|protected|noncomputable)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure)\s+([\w'.]+)"
)
hits = {s: [] for s in symbols}
lean_files = 0
for base, dirs, names in os.walk(root, followlinks=False):
    dirs[:] = [d for d in dirs if not d.startswith(".") and
               d not in {"node_modules", "__pycache__", "build", "Mathlib"} and
               not (Path(base) / d).is_symlink()]
    for name in names:
        f = Path(base) / name
        if f.is_symlink() or f.suffix not in {".lean", ".md", ".txt", ".json", ".jsonl"}:
            continue
        if f.suffix == ".lean":
            lean_files += 1
        if not f.is_file() or f.stat().st_size > 16_000_000:
            continue
        text = f.read_text(encoding="utf-8", errors="replace")
        for s in symbols:
            if s not in text:
                continue
            definitions = [m for m in decl.finditer(text) if m[1].split(".")[-1] == s]
            loc = str(f.relative_to(root))
            if definitions:
                for m in definitions:
                    hits[s].append(f"{loc}:{text.count(chr(10), 0, m.start()) + 1} (declaration)")
            else:
                hits[s].append(f"{loc} (mention only)")

print("Lean sources under the task directory:", lean_files)
print("Local toolchain:", {t: bool(shutil.which(t)) for t in ("lean", "lake")})
for s in symbols:
    print(s, ":", "; ".join(hits[s]) or "not found")
```
