```python
from pathlib import Path
import subprocess, time

work = Path("step12_o0qfd3t8").resolve()
exe = work / "search"
out = work / "retained_4_2_tail.txt"
assert exe.is_file() and not out.exists()

# Complete the five-interior-step case. The first 100 reversal orbits
# were exhausted in the previous run.
start = time.monotonic()
skip = 100
totals = [137737, 147904, 60237, 12846, 1532, 100]
memo, retained = 97410, 0
while skip < 3480 and time.monotonic() - start < 245:
    count = min(150, 3480 - skip)
    result = subprocess.run(
        [str(exe), "4", "2", str(skip), str(count), str(out)],
        text=True, capture_output=True, check=True
    ).stdout.strip()
    print(result, flush=True)
    fields = dict(f.split("=", 1) for f in result.split())
    assert int(fields["finished"]) == count
    ns = list(map(int, fields["nodes[d=0..k]"].split(","))) if "nodes[d=0..k]" in fields else list(
        map(int, result.split("nodes[d=0..k]=", 1)[1].split()[0].split(","))
    )
    assert len(ns) == 6 and ns[-1] == count
    totals = [x+y for x,y in zip(totals,ns)]
    memo += int(fields["memo_hits"])
    retained += int(fields["retained"])
    skip += count

print("five-interior case: exhausted masks", skip, "of 3480; nodes by dimension",
      totals, "memo hits", memo, "retained", retained)
if skip == 3480:
    previous = [
        [673,1160], [680,1160], [112,250],
        [77754,79031,29146,5790], [28697,30585,10860,2320]
    ]
    grand = [totals[d] + sum(ns[d] for ns in previous if d < len(ns))
             for d in range(6)]
    print("all six mask types: nodes by dimension",grand,"total",sum(grand),
          "memo hits",memo+62+55+26+39217+18026)
with out.open() as f:
    for i, line in enumerate(f):
        if i == 30: break
        print(line.rstrip())
```
