```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
from time import monotonic

# Test interacting interior cycles: an arbitrary stack of triangulated
# square annuli, with a square wheel at the bottom. Deleting the top hub
# gives the disk. In a prefix try a stronger condition: all faces rainbow,
# all non-rim demands satisfied. Defer the four exposed rim demands and
# record their actual neighbor colors. Markings in the prefix then cost
# nothing. The FINAL annulus may use nonproper colors anywhere not forced.
start = monotonic()
C = range(4)
cap = tuple(15 if m.bit_count() >= 3 else m for m in range(16))
def bm(cs): return sum(1<<c for c in set(cs))
def proper(c): return all(x!=y for x,y in zip(c,c[1:]+c[:1]))
def normF(fs): return tuple(sorted(tuple(sorted(f)) for f in fs))
D = [tuple((a+j*d)%4 for j in C) for a in C for d in (1,-1)]
perms = list(permutations(C))
maps = [[bm(p[c] for c in C if m>>c&1) for m in range(16)] for p in perms]

@lru_cache(None)
def label(cs):
    vals = tuple(dict.fromkeys(cs))
    canonical = tuple(vals.index(c) for c in cs)
    return canonical,tuple(j for j,p in enumerate(perms) if tuple(p[c] for c in cs)==canonical)

def profile(cs,ms):
    cc,js = label(cs)
    return cc,min(tuple(maps[j][m] for m in ms) for j in js)

def annuli():
    ans = {}
    for ones in combinations(range(8),4):
        for off in C:
            i,j = 0,off
            F = []
            for t in range(8):
                if t in ones:
                    F.append((i,(i+1)%4,4+j))
                    i=(i+1)%4
                else:
                    F.append((i,4+j,4+(j+1)%4))
                    j=(j+1)%4
            sphere=F+[(8,a,(a+1)%4) for a in C]+[(9,4+a,4+(a+1)%4) for a in C]
            E=Counter(tuple(sorted((u,v))) for f in sphere for u,v in combinations(f,2))
            if len(set(normF(sphere)))!=16 or any(t!=2 for t in E.values()): continue
            N=[set() for _ in range(10)]
            for u,v in E:
                N[u].add(v); N[v].add(u)
            if min(map(len,N))<4 or any(len(N[u]&N[v])!=2 for u,v in E): continue
            key=min(normF(tuple(v if v<4 else 4+p[v-4] for v in f) for f in F) for p in D)
            ans[key]=None
    return sorted(ans)

geometry = annuli()
# Outer labels were quotiented above. Include every inner labeling of every
# strip when growing further, and also when testing a final annulus.
assert all(min(normF(tuple(p[v] if v<4 else 4+q[v-4] for v in f) for f in F)
               for q in D) in geometry for F in geometry for p in D)
canoncs = sorted({label(cs)[0] for cs in product(C,repeat=4) if proper(cs)})
outer = list(product(C,repeat=4))
wheel = set()
for cs in canoncs:
    for h in C:
        if h in cs or len(set(cs))<3: continue
        wheel.add(profile(cs,tuple(cap[bm((h,cs[i-1],cs[(i+1)%4]))] for i in C)))

middle,terminal,allstates = [],[],set(wheel)
for F in geometry:
    N = [set() for _ in range(8)]
    for f in F:
        for u,v in combinations(f,2):
            N[u].add(v); N[v].add(u)
    inc = [sum(1<<i for i,f in enumerate(F) if v in f) for v in range(8)]
    mid,final = set(),set()
    for cs,Y in product(canoncs,outer):
        c=cs+Y
        new=tuple(bm(c[u] for u in N[v] if u>=4) for v in C)
        seen=tuple(cap[bm(c[u] for u in N[v])] for v in range(4,8))
        R=sum(1<<i for i,f in enumerate(F) if len({c[u] for u in f})==3)
        if R==255:
            st=profile(Y,seen)
            allstates.add(st)
            mid.add((cs,new,st))
        bad=sum(1<<v for v in C if seen[v]!=15)
        final.add((cs,new,R,bad))
    middle.append(mid)
    terminal.append((inc,final))

states=sorted(allstates)
ids={s:i for i,s in enumerate(states)}
def endian(mask):
    while mask:
        b=mask&-mask
        yield b.bit_length()-1
        mask^=b

@lru_cache(None)
def capable(cs,new):
    ans=0
    for i,(cc,ms) in enumerate(states):
        if cs==cc and all(cap[a|b]==15 for a,b in zip(ms,new)): ans|=1<<i
    return ans

trans=[]
for mid in middle:
    d={}
    for cs,new,st in mid: d[st]=d.get(st,0)|capable(cs,new)
    trans.append([(m,1<<ids[st]) for st,m in d.items() if m])

def step(B,j): return sum(out for req,out in trans[j] if B&req)
def insert(bucket,b,tag):
    if any(a&b==a for a,_ in bucket): return
    bucket[:]=[(a,p) for a,p in bucket if a&b!=b]
    bucket.append((b,tag))

I=sum(1<<ids[s] for s in wheel)
basis=[(I,())]
expanded=set()
for rnd in range(100):
    todo=[(a,p) for a,p in basis if a not in expanded]
    if not todo: break
    for a,p in todo:
        expanded.add(a)
        for j in range(len(geometry)): insert(basis,step(a,j),p+(j,))
    if any(not a for a,p in basis): break
    if monotonic()-start>160: break
print("square annuli up to outer relabeling",len(geometry),"proper prefix profiles",len(states),
      "initial profiles",I.bit_count(),"minimal prefix tables",len(basis),
      "expanded",len(expanded),"sizes",Counter(b.bit_count() for b,p in basis),
      "closed",all(b in expanded for b,p in basis),flush=True)
if not all(b for b,p in basis):
    p=next(p for b,p in basis if not b)
    print("proper-prefix strategy gap; strips",p,[geometry[j] for j in p],flush=True)

# For fixed base colors use all admissible marked faces (R), provided every
# still-unsatisfied corner touches a marked face. Bit m records mask m.
@lru_cache(None)
def markbits(inc,R,bad):
    ans=0
    m=R
    while True:
        if all(m&inc[v] for v in endian(bad)): ans|=1<<m
        if not m: return ans
        m=(m-1)&R

allm=(1<<256)-1
tests=0
gaps=[]
for B,p in basis:
    if not B: continue
    for j,(inc,opts) in enumerate(terminal):
        W=0
        for cs,new,R,outerbad in opts:
            for i in endian(B):
                cc,ms=states[i]
                if cc!=cs: continue
                bad=outerbad<<4 | sum(1<<v for v in C if cap[ms[v]|new[v]]!=15)
                W|=markbits(tuple(inc),R,bad)
            if W==allm: break
        tests+=1
        if W!=allm: gaps.append((p,j,next(endian(allm^W)),256-W.bit_count()))
print("prefix-table/final-strip tests",tests,"all-mask strategy gaps",len(gaps),
      "first gaps (prefix, final strip, first missing mask, total missing)",gaps[:6],
      "seconds",round(monotonic()-start,2))
```
