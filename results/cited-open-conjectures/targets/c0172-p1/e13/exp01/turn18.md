```python
from itertools import combinations, product, permutations
from functools import lru_cache
from collections import Counter
import base64, zlib, json, time
from pysat.solvers import Solver

tic=time.monotonic()
def edge(a,b): return min(a,b),max(a,b)

@lru_cache(None)
def disks(k,t):
    if k==2: return ((),) if not t else ()
    out=[]
    for j in range(1,k-1):
        split=([(0,j)] if j>1 else [])+([(j,k-1)] if j<k-2 else [])
        for s in range(t+1):
            A=tuple(range(j+1))+tuple(range(k,k+s))
            B=tuple(range(j,k))+tuple(range(k+s,k+t))
            for a in disks(j+1,s):
                ea=[edge(A[x],A[y]) for x,y in a]
                for b in disks(k-j,t-s):
                    out.append(tuple(sorted(split+ea+[edge(B[x],B[y]) for x,y in b])))
    if t:
        for d in disks(k+1,t-1):
            if (0,k-1) not in d: out.append(tuple(sorted(d+((0,k),(k-1,k)))))
    return tuple(out)

def build(p):
    if p[0]=="seed": return p[1],disks(4,p[1])[p[2]]
    b,g,child=p;t,d=build(child);x=4+t;a=(b-1)%4;c=(b+1)%4
    lab=lambda u:x if u==b else u
    E={edge(lab(i),lab(j)) for i,j in d}|{edge(a,x),edge(c,x),edge(b,x)}
    v=x+1
    for bit,u in ((1,a),(2,c)):
        if bit&g:E.update(edge(v,j) for j in (u,b,x));v+=1
    return v-4,tuple(sorted(E))

archive="c-n1{I|{@w3`FmeT7^DQ?3^X2+niwU54$!PYe3~2i+O{e=lH(w=O88y+8`SwzX-l)2Fq}6P`Wa-3_Zi0K@`Y<pj}eEktxuf>Euk_GIay;O-|}EdhGu(JCtS;GqoZWxK(B!DZ}loowrrW*l=+lsX}TZ9&1@OZ!M|jEJr0;rb-9CQVP~m4eoLPEGTD0`~WjmwZ#"
seed=list(map(build,json.loads(zlib.decompress(base64.b85decode(archive)))))
rim=((0,1),(1,2),(2,3),(0,3))
perms=list(permutations(range(4)))
@lru_cache(None)
def canon(w):
    p=tuple(dict.fromkeys((*w,0,1,2,3)))
    return tuple(p.index(c) for c in w),perms.index(p)
ws=sorted({canon(w)[0] for w in product(range(4),repeat=4)})
P=[]; ids={}
def intern(rows):
    if rows not in ids: ids[rows]=len(P);P.append(rows)
    return ids[rows]
def maximal(rows):
    keep=[]
    for r in sorted(set(rows),key=lambda q:(-q.bit_count(),q)):
        if not any(r&s==r for s in keep):keep.append(r)
    return intern(tuple(sorted(keep)))
empty=intern(())

def direct(t,d):
    n=4+t; nb=[set() for _ in range(n)]
    for a,b in rim+d:
        assert b not in nb[a]
        nb[a].add(b);nb[b].add(a)
    X=lambda v,c:4*v+1+c
    cs=[]
    for v in range(n):
        cs.append([X(v,c) for c in range(4)])
        cs.extend([-X(v,a),-X(v,b)] for a,b in combinations(range(4),2))
        if v>=4:
            for omit in combinations(range(4),2):
                cs.append([X(u,c) for u in nb[v] for c in range(4) if c not in omit])
    z=4*n;flags=[]
    for i in range(4):
        seen=list(range(z+1,z+5));sat=z+5;fs=list(range(z+6,z+10));z+=9;flags+=fs
        for c,y in enumerate(seen):
            cs.append([-y]+[X(v,c) for v in nb[i]])
            cs.extend([y,-X(v,c)] for v in nb[i])
        cs.extend([-sat,seen[a],seen[b]] for a,b in combinations(range(4),2))
        cs.extend([sat]+[-seen[c] for c in H] for H in combinations(range(4),3))
        for f,y in zip(fs,seen):cs.extend(([-sat,f],[-y,f],[-f,y,sat]))
    sig=[]
    for w in ws:
        rows=[]
        with Solver(name='g3',bootstrap_with=cs) as S:
            for i,c in enumerate(w):S.add_clause([X(i,c)])
            while S.solve():
                acc=set(S.get_model())&set(flags)
                for x in flags:
                    if x not in acc and S.solve(assumptions=[*acc,x]):
                        acc.update(set(S.get_model())&set(flags))
                rows.append(sum(1<<j for j,x in enumerate(flags) if x in acc))
                S.add_clause([x for x in flags if x not in acc])
        sig.append(maximal(rows))
    return (int((0,2) in d)+2*int((1,3) in d),
            sum(1<<i for i in range(4) if len(nb[i])>2),tuple(sig))

# A binary split across a two-edge path a-x-c produces two quadrilateral
# children. With b and d the opposite outer corners and x the new interior
# vertex, left replaces d by x and right replaces b by x. The only possible
# duplicate non-seam edge is a-c. At x and at BOTH shared poles take unions.
def glued_graph(l,r,b):
    t,L=l;u,R=r;d=b^2;x=4
    labL=[0,1,2,3]+list(range(5,5+t));labL[d]=x
    labR=[0,1,2,3]+list(range(5+t,5+t+u));labR[b]=x
    E={edge(labL[i],labL[j]) for i,j in rim+L}
    F={edge(labR[i],labR[j]) for i,j in rim+R}
    seam={edge(x,(b-1)%4),edge(x,(b+1)%4)}
    if E&F!=seam: return None
    return t+u+1,tuple(sorted((E|F)-set(rim)))

maps=[[sum(1<<p[c] for c in range(4) if m>>c&1) for m in range(16)] for p in perms]
@lru_cache(None)
def relabel(id,pi):
    lut=maps[pi]
    return tuple(sum(lut[(r>>(4*j))&15]<<(4*j) for j in range(4)) for r in P[id])

@lru_cache(None)
def transitions(wi,b):
    d=b^2;w=ws[wi];T=[]
    for x in range(4):
        L=list(w);L[d]=x;R=list(w);R[b]=x
        l,p=canon(tuple(L));r,q=canon(tuple(R));T.append((ws.index(l),p,ws.index(r),q))
    return T
sat=[sum((15 if ((x>>(4*i))&15).bit_count()>=3 else ((x>>(4*i))&15))<<(4*i)
         for i in range(4)) for x in range(65536)]

@lru_cache(maxsize=180000)
def lift(l,p,r,q,b,need):
    d=b^2;pm=65535^((15<<(4*b))|(15<<(4*d)))
    return maximal(sat[((L|R)&pm)|(L&(15<<(4*b)))|(R&(15<<(4*d)))]
         for L in relabel(l,p) for R in relabel(r,q)
         if (((L>>(4*d))|(R>>(4*b)))&15).bit_count()>=need)

@lru_cache(maxsize=120000)
def union(ids):
    if len(ids)==1:return ids[0]
    return maximal(x for i in ids for x in P[i])

def compose(L,R,b):
    d=b^2;pch=1<<((b+1)%2)
    if L[0]&R[0]&pch:return None
    ch=(L[0]|R[0])&pch
    hit=(15^((1<<b)|(1<<d)))|(L[1]&(1<<b))|(R[1]&(1<<d))
    need=3 if L[1]&(1<<d) or R[1]&(1<<b) else 2
    sig=tuple(union(tuple(sorted({lift(L[2][l],p,R[2][r],q,b,need)
                                  for l,p,r,q in transitions(wi,b)}))) for wi in range(len(ws)))
    return ch,hit,sig

@lru_cache(None)
def le(i,j):
    return i==j or all(any(x&y==x for y in P[j]) for x in P[i])
def dominates(a,b):
    return a[0]&b[0]==a[0] and a[1]&b[1]==b[1] and all(le(i,j) for i,j in zip(a[2],b[2]))

signs=[direct(t,d) for t,d in seed]
assert len(set(signs))==37
checks=0
for i,j in ((0,0),(0,1),(2,5),(9,14),(22,18),(36,33)):
    for b in (0,1):
        g=glued_graph(seed[i],seed[j],b);s=compose(signs[i],signs[j],b)
        assert s==(None if g is None else direct(*g)),(i,j,b)
        checks+=1
print("independent direct-vs-binary checks",checks,flush=True)

F={s:i for i,s in enumerate(signs)};proof=[(-1,i) for i in range(len(signs))]
done=set();depth=0
while True:
    active=list(F.items());depth+=1;added=tried=0
    for L,li in active:
        if L not in F:continue
        for R,ri in active:
            if R not in F:continue
            for b in (0,1):
                tag=(li,ri,b)
                if tag in done:continue
                done.add(tag); tried+=1
                s=compose(L,R,b)
                if s is None or any(dominates(o,s) for o in F):continue
                for o in [o for o in F if dominates(s,o)]:del F[o]
                F[s]=len(proof);proof.append(tag);added+=1
        if time.monotonic()-tic>238:break
    print("depth",depth,"pairs/orientations tested",tried,"new records",added,
          "frontier",len(F),"elapsed",round(time.monotonic()-tic,2),flush=True)
    if not added or time.monotonic()-tic>238:break
fixed=all((i,j,b) in done for i in F.values() for j in F.values() for b in (0,1))
size=[0]*len(proof)
for i,p in enumerate(proof):
    size[i]=seed[p[1]][0] if p[0]==-1 else 1+size[p[0]]+size[p[1]]
record=[proof,list(F.values())]
print("binary fixed point",fixed,"active by number of interiors",sorted(Counter(size[j] for j in F.values()).items()),
      "not dominated by any unary representative",sum(not any(dominates(t,s) for t in signs) for s in F),
      "construction DAG [records,active IDs], record [-1,seed ID] or [left,right,b]:",
      base64.b85encode(zlib.compress(json.dumps(record,separators=(',',':')).encode(),9)).decode(),flush=True)
```
