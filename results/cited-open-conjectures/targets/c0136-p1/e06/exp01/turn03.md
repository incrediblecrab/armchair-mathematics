```python
from pathlib import Path
from subprocess import run, TimeoutExpired
from time import monotonic

work = Path("/tmp/dvv24-g1w8tt6n")
source = work / "scan.cpp"
if not source.is_file():
    print("Checkpoint source did not persist; a standalone build is needed.")
else:
    text = source.read_text().replace("ratio[", "scaleRatio[")
    source.write_text(text)
    start = monotonic()
    build = run(["c++", "-std=c++17", "-O3", "-DNDEBUG", "scan.cpp",
                 "-lgmpxx", "-lgmp", "-o", "scan"],
                cwd=work, capture_output=True, text=True, timeout=40)
    if build.returncode:
        print(build.stderr, flush=True)
    else:
        try:
            result = run(["./scan", "20"], cwd=work, text=True, capture_output=True,
                         timeout=max(1, 280 - (monotonic() - start)))
            print(result.stdout, end="")
            print(result.stderr, end="")
            print("return code:", result.returncode)
        except TimeoutExpired as exc:
            print((exc.stdout or b"").decode())
            print((exc.stderr or b"").decode())
            print("Time slice ended; completed layers are checkpointed.")
        print("checkpoint layers:", sorted(int(p.stem[5:]) for p in work.glob("layer*.bin")))
```
