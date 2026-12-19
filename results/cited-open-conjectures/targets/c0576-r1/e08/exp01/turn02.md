```python
from pathlib import Path
p = Path.cwd() / 'kv_budget3_core.py'
print('core available:', p.is_file(), flush=True)
if not p.is_file():
    raise RuntimeError('The previous run did not persist its working-directory artifact')
exec(compile(p.read_text(), str(p), 'exec'))
print('line/plane counts, intervals, partitions, tight inequalities:',len(lines),len(planes),sum(sub(u,g) and u!=g for u in flats for g in flats),len(rows),len(tight))
print('slope pairs:',Counter(slopes(r) for r in rows))
seen=set()
for f in var:
    if f in seen:continue
    orbit={p[f] for p in group}
    seen.update(orbit)
    e=np.eye(1,n,idx[f],dtype=int)[0]
    lo,hi=bound(-e),bound(e)
    print(name(f),'orbit',len(orbit),'range',None if lo is None else -lo[0],None if hi is None else hi[0], 'upper certificate',None if not hi else [(str(w),[(name(var[j]),k) for j,k in tight[i][0]],int(rhs[i])) for i,w in hi[1].items()])
print('tight row arities:',Counter(len(row) for row,b in tight))
print('group size:',len(group))
```

