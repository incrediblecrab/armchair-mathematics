```python
from pathlib import Path
import json
import subprocess
import sys

w = Path("endpoint8194-goetku75").resolve()
if not (w / "checkpoint.json").is_file():
    w = Path("/home/runner/work/_temp/w/endpoint8194-goetku75")
st = json.loads((w / "checkpoint.json").read_text())
print("Resuming after prime", st["old"], "with", len(st["states"]),
      "endpoint assignments; completed buckets of next join:", st["cursor"], flush=True)

with (w / "stages.log").open("a") as log:
    proc = subprocess.Popen([sys.executable, "-u", str(w / "run.py"), "245"],
                            stdout=subprocess.PIPE, text=True)
    for line in proc.stdout:
        log.write(line)
        log.flush()
        if line.startswith("stage "):
            fields = line.split()
            if int(fields[3]) < 22 and fields[7] == fields[11] == "2":
                continue
        if not line.startswith("Gaps >=30:"):
            print(line.rstrip(), flush=True)
    if proc.wait():
        raise RuntimeError(f"Join driver exited with status {proc.returncode}")

st = json.loads((w / "checkpoint.json").read_text())
print("Last fully processed prime:", st["old"], "survivors:", len(st["states"]),
      "bits per endpoint:", 8195 - st["old"])
```
