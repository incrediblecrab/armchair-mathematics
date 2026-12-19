```python
from pathlib import Path
from collections import deque, Counter
from itertools import product
from functools import lru_cache

module = Path("/tmp/strip_transfer_9qcecl99.py")
exec(compile(module.read_bytes(), str(module), "exec"))

# Compare guarded paths at every boundary coloring, up to color renaming.
# P <= Q means every feasible row of P can be replaced in Q by a row
# with identical boundary colors and at least as much seen-color information.
types = [q for q in product(C, repeat=4)
         if tuple(dict.fromkeys(q)) == tuple(range(len(set(q))))]
@lru_cache(None)
def prof(d):
    return tuple(path(*q,d) for q in types)

@lru_cache(None)
def rowle(a,b):
    return all((x|y)==y for x,y in zip(a,b))

@lru_cache(None)
def le(d,e):
    return all(all(any(rowle(r,s) for s in B) for r in A)
               for A,B in zip(prof(d),prof(e)))

# For lengths >=2 both guards have degree >=3. Right extension preserves
# domination: the only forgotten vertex is tested by joining its two masks.
basis = []
pending = deque()
def insert(d):
    if any(le(e,d) for e in basis): return
    basis[:] = [e for e in basis if not le(d,e)]
    basis.append(d)
    pending.append(d)

digits = "0123"
for x,y in product(digits,repeat=2): insert(x+y)
while pending:
    d = pending.popleft()
    if d in basis:
        for x in digits: insert(d+x)
basis.sort(key=lambda d:(len(d),d))
assert all(any(le(e,d) for e in basis)
           for d in [x+y for x,y in product(digits,repeat=2)]
                    +[e+x for e in basis for x in digits])
print("guarded path boundary types:",len(types),
      "closed domination basis for ALL lengths >=2:",basis,flush=True)

# Open two-pole disks: V may have any positive path length, H any length
# >=2 (so different H sectors never introduce duplicate pole-pole edges).
alpha = [('V',d) for d in list(digits)+basis]+[('H',d) for d in basis]
@lru_cache(None)
def entry(q,b,s):
    o,d=q
    if o=='V':
        return tuple((t,*r) for t in C for r in path(0,b,s,t,d))
    return tuple((t,a,B,l,r) for t in C for l,r,a,B in path(s,t,0,b,d))

initial=tuple((s,0,0,0) for s in C)
@lru_cache(None)
def advance(st,q,b):
    rows=[set() for _ in C]
    for s,A,B,L in st:
        for t,a,c,l,r in entry(q,b,s):
            if J(L,l)==15:
                rows[t].add((J(A,a),J(B,c),r))
    return tuple((t,*r) for t in C for r in maximal(rows[t]))

def advance2(st,q):
    return tuple(advance(st[b],q,b) for b in (0,1))

def accepts(st,need=(3,3)):
    return tuple(any(r==15 and a.bit_count()>=need[0] and b.bit_count()>=need[1]
                     for _,a,b,r in z) for z in st)

seen={}
todo=deque()
singles=Counter()
for q in alpha:
    st=advance2((initial,initial),q)
    need=(3,3)
    if q[0]=='V' and len(q[1])==1:
        m=int(q[1])
        need=(2+bool(m&1),2+bool(m&2))
    ans=accepts(st,need)
    singles[ans]+=1
    if not any(ans): print("REJECT singleton",q); break
    if st not in seen:
        seen[st]=(q,)
        todo.append(st)
else:
    transitions=Counter()
    while todo:
        st=todo.popleft()
        for q in alpha:
            z=advance2(st,q)
            ans=accepts(z)
            transitions[ans]+=1
            if not any(ans):
                print("REJECT open word",seen[st]+(q,),flush=True)
                todo.clear()
                break
            if z not in seen:
                seen[z]=seen[st]+(q,)
                todo.append(z)
    print("open alphabet",len(alpha),"macrostate pairs",len(seen),
          "singleton acceptance",dict(singles),"transition acceptance",dict(transitions),
          "shortest reaching lengths",dict(Counter(map(len,seen.values()))),flush=True)
```


