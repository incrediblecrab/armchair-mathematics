```python
from functools import lru_cache
from collections import Counter

def walk(tape, roots, lim, step, visit, ordered=(0,0,0), dedup=True):
    k=len(tape)
    if roots.bit_count()==1 and visit(k,tape[-1]):
        return True
    if k==lim:
        return False
    J,I,O=ordered
    for j in range(J,k):
        for i in range(I if j==J else 0,j+1):
            rr=(roots & ~((1<<i)|(1<<j))) | (1<<k)
            if rr.bit_count()>lim-k:
                continue
            for op in range(O if (j,i)==(J,I) else 0,2):
                v=step(op,tape[i],tape[j])
                if v is None or (dedup and v in tape):
                    continue
                tape.append(v)
                done=walk(tape,rr,lim,step,visit,(j,i,op),dedup)
                tape.pop()
                if done:
                    return True
    return False

# Characteristic two, m=7. In the 3-leaf case y may be a scalar:
# include ALL x,y,e circuits symbolically, even of symbolic degree >7.
X,Y,E=[frozenset([h]) for h in ((1,0,0),(0,1,0),(0,0,1))]
@lru_cache(maxsize=40000)
def vstep(op,a,b):
    if not op:
        return a^b
    d=set()
    for i,j,h in a:
        for I,J,H in b:
            d.symmetric_difference_update([(i+I,j+J,h+H)])
    return frozenset(d)

targets={}
def put(q,both,k,kind):
    s=0
    for i,j,h in q:
        if h and (not both or j):
            s ^= 1<<(i+64*(0 if both else j))
    targets.setdefault(s,{}).setdefault(kind,(k,sorted(q)))

for leaves in ([X,E],[X,Y,E]):
    def visit(k,q):
        valid=all(sum(h)<=7 for h in q)
        if len(leaves)==2 and valid:
            put(q,False,k,"x,e")
        if len(leaves)==3:
            put(q,False,k,"x,scalar,e")
            if valid:
                put(q,False,k,"x,y,e")
                put(q,True,k,"x,e,e'")
    walk(list(leaves),(1<<len(leaves))-1,7,vstep,visit,dedup=False)

def exps(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b

D=max(h%64+h//64 for s in targets for h in exps(s))
print("total targets",len(targets),"by kind",
      Counter(t for ts in targets.values() for t in ts),"max degree",D,flush=True)
assert 2*D<64
mask=sum(1<<(i+64*j) for j in range(D+1) for i in range(D+1-j))
@lru_cache(maxsize=60000)
def ostep(op,a,b):
    if not op:
        return a^b
    if a.bit_count()>b.bit_count():
        a,b=b,a
    s=0
    for e in exps(a):
        s ^= b<<e
    return s if not s&~mask else None

found={0:1,1:1}
for axes in ([2],[1<<64],[2,1<<64]):
    allowed=set()
    for s in targets.keys()-found.keys():
        if all((2 in axes or h%64==0) and ((1<<64) in axes or h//64==0) for h in exps(s)):
            allowed.add(s)
    for lim in (7,8,9):
        for cs in ([],[1]):
            if not allowed:
                break
            def hit(k,s):
                if s in allowed:
                    allowed.remove(s)
                    found[s]=k
                return not allowed
            tape=axes+cs
            walk(tape,(1<<len(tape))-1,lim,ostep,hit)
    print("axes",axes,"uncovered",len(allowed),flush=True)

missing=targets.keys()-found.keys()
print("missing by kind",Counter(t for s in missing for t in targets[s]))
for s in sorted(missing)[:20]:
    print([(h%64,h//64) for h in exps(s)],targets[s])
# A connected 7-gate tape with four distinct leaves is a read-once tree.
# In char 2 extraction on such a tree discards witness-free summands of
# a mixed addition, distributes over disjoint products, and replaces
# witness leaves by 1. This case needs no enumeration.
```
