```python
from itertools import combinations as cb, permutations as pm, product
from collections import Counter
from functools import lru_cache

# Resolve the 42 surviving seven-vertex-overlap placements with actual defects.
def edge(u,v): return (min(u,v),max(u,v))
def target(C,P):
    return set(cb(sorted(C),2)) | {edge(c,p) for c in C for p in P} | {edge(a,b) for a,b in zip(P,P[1:])}
def mask(S): return sum(1<<v for v in S)
def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b

A=target(range(4),range(4,11))
V=tuple(range(15)); ALL=(1<<15)-1
pairs=set(cb(V,2))
sizes=[0]*7
single=[0]*15
def packed(pred):
    return int.from_bytes(bytes(sum(pred(8*j+i)<<i for i in range(8)) for j in range(4096)), 'little')
for u in V: single[u]=packed(lambda m:(m>>u)&1)
for d in range(4,7): sizes[d]=packed(lambda m:m.bit_count()==d)
@lru_cache(None)
def sup(m):
    if not m: return (1<<(1<<15))-1
    b=m&-m
    return single[b.bit_length()-1]&sup(m-b)

def adj(E):
    a=[0]*15
    for u,v in E:
        a[u]|=1<<v; a[v]|=1<<u
    return a

def projection(a):
    opt=single[:]; full=0
    hi=[u for u in V if a[u].bit_count()+3>=10]
    for C in cb(hi,4):
        m=mask(C)
        if any((a[u]|1<<u)&m!=m for u in C): continue
        W=ALL
        for u in C: W&=a[u]
        if W.bit_count()<4: continue
        f=sup(m); full|=f
        for u in C: opt[u]|=sup(m^(1<<u))
        for u in bits(W): opt[u]|=f
    good=sup(0)
    for f in opt: good&=f
    return good,full

def patterns(good,full,cap):
    # Unique outsider graph for each edge count; all links have size >=4.
    for oe in ((),((0,1),),((0,1),(1,2)),((0,1),(1,2),(0,2))):
        deg=[sum(i in e for e in oe) for i in range(3)]
        pools=[[((good if q==2 else good&full)&sizes[d],d)
                for d in range(max(4,5-q),7)] for q in deg]
        for triple in product(*pools):
            fs,ds=zip(*triple)
            if all(fs) and len(oe)+sum(ds)<=cap:
                yield oe,fs

def hasH(a):
    hi=[u for u in range(len(a)) if a[u].bit_count()>=10]
    def path(v,remain,need):
        if not need: return True
        return any(path(w,remain^(1<<w),need-1) for w in bits(a[v]&remain))
    for C in cb(hi,4):
        m=mask(C)
        if any((a[u]|1<<u)&m!=m for u in C): continue
        W=(1<<len(a))-1
        for u in C: W&=a[u]
        if W.bit_count()>=7 and any(path(w,W^(1<<w),6) for w in bits(W)):
            return True
    return False

def placements():
    seen=set()
    perms=[dict(zip(range(1,4),p)) for p in pm(range(1,4))]
    for c in range(4):
        for P in cb(range(4,11),6-c):
            if P>tuple(sorted(14-v for v in P)): continue
            I=tuple(range(1,c+1))+P
            S={0,*I}
            if sum(u in S and v in S for u,v in A)<19: continue
            for b in (3,4):
                for SC in cb(I,b):
                    J=tuple(v for v in I if v not in SC)
                    for slots in pm(range(1,7),len(J)):
                        new=iter(range(11,15))
                        C=SC+tuple(next(new) for _ in range(4-b))
                        D=dict(zip(slots,J))
                        Q=(0,)+tuple(D[p] if p in D else next(new) for p in range(1,7))
                        B=target(C,Q)
                        if len(A&B)!=19: continue
                        key=min((tuple(sorted(m.get(v,v) for v in C)),tuple(m.get(v,v) for v in Q)) for m in perms)
                        if key not in seen:
                            seen.add(key); yield B

stats=Counter(); ex=None
for B in placements():
    U=A|B
    for F in [()]+[(e,) for e in sorted(pairs-U)]:
        E=U|set(F); cap=15-len(F)
        if not next(patterns(*projection(adj(E)),cap),None): continue
        stats['intact survivors']+=1
        defects=[(u,v) for u in sorted(A-B) for v in sorted(B-A)]
        defects.extend((e,e) for e in sorted(A&B))
        for e,f in defects:
            h=cap-(e==f)
            if h<14: continue
            stats['defect assignments within budget']+=1
            base=adj(E-{e,f})
            if hasH(base): continue
            stats['target-free punctured cores']+=1
            p=list(patterns(*projection(base),h))
            if not p: continue
            stats['punctured cores passing outside projection']+=1
            for oe,fs in p:
                for L in product(*(tuple(bits(z)) for z in fs)):
                    # Order links on interchangeable outsiders.
                    if len(oe) in (0,3) and not L[0]<=L[1]<=L[2]: continue
                    if len(oe)==1 and L[0]>L[1] or len(oe)==2 and L[0]>L[2]: continue
                    a=base[:]+list(L)
                    for i,l in enumerate(L,15):
                        for v in bits(l): a[v]|=1<<i
                    for i,j in oe:
                        a[15+i]|=1<<(15+j); a[15+j]|=1<<(15+i)
                    stats['complete link assignments']+=1
                    if max(z.bit_count() for z in a)==17: continue
                    stats['without a universal vertex']+=1
                    if hasH(a): continue
                    stats['target-free full hosts']+=1
                    for u,v in cb(range(18),2):
                        if a[u]>>v&1: continue
                        a[u]^=1<<v; a[v]^=1<<u
                        ok=hasH(a)
                        a[u]^=1<<v; a[v]^=1<<u
                        if not ok: break
                    else:
                        stats['saturated']+=1
                        if ex is None: ex=[(u,v) for u,v in cb(range(18),2) if a[u]>>v&1]
print(dict(stats))
print('saturated certificate:',ex)
```
