```python
import os
import re
import shutil
import sys
from pathlib import Path

# Separate actual algebra data from the Russian localization files in the prior scan.
name_rx = re.compile(
    r"ctbllib|atlasrep|ctospora|ctprimar|ctoline|ctomaxi|ctocliff|"
    r"gap[-_]?(?:core|libs|character-tables)|libgap|"
    r"^(?:ctlist|ctgeneri)\.(?:tbl|g)(?:\.gz)?$|"
    r"rudvalis|janko|fischer.?23|"
    r"^(?:j3(?:[.:_]2)?|j4|fi23|ru)(?:$|[._-]|g[0-9])", re.I)
localization = re.compile(
    r"(?:^|/)(?:locales?|locale-data|i18n|nls|msgs|translations?|"
    r"tesseract-ocr|hunspell|aspell|myspell|hyphen|man|languages?)(?:/|$)", re.I)
archive_rx = re.compile(r"(?:gap(?:4)?|sage(?:math)?|oscar|atlasrep|ctbllib)[-_0-9.].*"
                        r"\.(?:deb|rpm|whl|tar(?:\.(?:gz|xz|bz2|zst))?|zip)$", re.I)

roots = [Path(p) for p in ("/usr/share", "/usr/lib", "/usr/lib64",
                            "/usr/local/share", "/usr/local/lib", "/opt",
                            "/var/cache/apt/archives")]
cwd = Path.cwd().resolve()
if cwd not in (Path(cwd.anchor), Path.home().resolve()):
    roots.append(cwd)
roots = sorted({p.resolve() for p in roots if p.is_dir()}, key=lambda p: len(p.parts))
scan = []
for p in roots:
    if not any(p.is_relative_to(q) for q in scan):
        scan.append(p)

matches = []
for root in scan:
    for folder, dirs, files in os.walk(root, followlinks=False):
        dirs[:] = [d for d in dirs if d not in
                   {".git", "__pycache__", "home", "Users", "session-state"}
                   and not localization.search(folder + "/" + d)]
        for n in files + dirs:
            if not (name_rx.search(n) or archive_rx.fullmatch(n)):
                continue
            if re.fullmatch(r"ru(?:[._-].*)?", n, re.I):
                if not re.search(r"\.(?:tbl|gap|json|mtx|perm|m|g|dat|atlas)(?:\.gz)?$", n, re.I):
                    continue
                if any((Path(folder) / (lang + n[2:])).exists() for lang in ("de", "fr", "en")):
                    continue
            matches.append(str(Path(folder) / n))
print("Algebra-data candidates:", len(matches))
for p in sorted(matches)[:150]:
    print(p)
print("Local algebra programs:", {s: p for s in
      ("gp", "macaulay2", "M2", "singular", "Singular", "magma", "julia", "gap", "sage")
      if (p := shutil.which(s))})
```

