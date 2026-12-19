```python
import importlib.util
import json
import tempfile
from collections import Counter
from time import monotonic

module_path = "/tmp/twoflip_8weqiqob.py"
spec = importlib.util.spec_from_file_location("twoflip", module_path)
tf = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tf)

checkpoint = tempfile.NamedTemporaryFile(mode="w", prefix="twoflip_results_",
                                         suffix=".jsonl", delete=False)
print("Checkpoint:", checkpoint.name, flush=True)
start = monotonic()
stop = False
for n in (5, 6):
    seeds, jobs = tf.jobs(n)
    totals = Counter()
    mixed_examples = []
    for index, job in enumerate(jobs):
        try:
            stats, first = tf.search(job)
        except tf.Hit as hit:
            record = {"n": n, "key": tf.key(job), "hit": hit.args[0]}
            print("STRICT HIT", record, flush=True)
            print(json.dumps(record), file=checkpoint, flush=True)
            stop = True
            break
        totals.update(stats)
        record = {"n": n, "key": tf.key(job), "stats": stats, "first_mixed": first}
        print(json.dumps(record), file=checkpoint, flush=True)
        if first is not None and len(mixed_examples) < 3:
            mixed_examples.append((tf.key(job), first))
        if (index + 1) % 25 == 0:
            print("Progress", n, index + 1, "/", len(jobs),
                  "elapsed", round(monotonic()-start, 1), flush=True)
        if monotonic()-start > 235:
            stop = True
            break
    print("A"+str(n), "completed", sum(1 for _ in range(index+1)) - int("hit" in record),
          "of", len(jobs), "totals", dict(totals),
          "first mixed examples", mixed_examples, flush=True)
    if stop:
        break
checkpoint.close()
```
