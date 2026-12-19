```python
from pathlib import Path
from time import monotonic
from functools import reduce
from math import gcd
import json

# Load relative to the working directory, not the runner's script directory.
module = Path.cwd() / "cap8_exact.py"
if module.is_file():
    exec(compile(module.read_text(), str(module), "exec"), globals())
else:
    E = [(4*j+i,4*j+(i+1)%4) for j in range(2) for i in range(4)]
    E += [(i,i+4) for i in range(4)] + [(0,2),(5,7)]
    adj = [[] for _ in range(8)]
    for j,(u,v) in enumerate(E):
        adj[u].append((v,1<<j))
        adj[v].append((u,1<<j))
    cycles = set()
    def dfs(s,u,seen,m):
        for v,b in adj[u]:
            if v==s and seen.bit_count()>=3:
                cycles.add(m|b)
            elif v>s and not (seen>>v)&1:
                dfs(s,v,seen|1<<v,m|b)
    for s in range(8):
        dfs(s,s,1<<s,0)
    cycles = sorted(cycles,key=lambda c:(c.bit_count(),c))
    sigs = [0,1,3,5,6,7,15,17,18,19,20,21,22,23,25,26,27,28,30,51,53,54,60,83,85,90,99]
    cuts = [sum(1<<j for j,(u,v) in enumerate(E) if (s>>u ^ s>>v)&1) for s in range(128)]
    def bits(m):
        while m:
            t=m&-m
            yield t.bit_length()-1
            m-=t

# Start with the signed odd-cycle-cover polyhedron rather than insert cycles
# one by one. Coordinates are (h,N,L), N=q+2h. Initially N>=7h>=0,
# L>=0 and L(C)>=N for each odd C. Its generators follow from Prop. 3
# applied to the planar graph with positive edges subdivided once: projecting
# its integral edge-cover polyhedron by summing along each path preserves
# integrality, and the minimal covers are exactly the minimal p XOR cuts.
def clipped(p,b,deadline):
    odd=[c for c in cycles if (c&p).bit_count()%2]
    masks=[]
    for m in sorted((p^t for t in cuts),key=int.bit_count):
        if not any(j&m==j for j in masks):
            masks.append(m)
    e14=[tuple(int(i==j) for j in range(14)) for i in range(14)]
    R=[(0,0)+v for v in e14]
    for m in masks:
        v=tuple((m>>j)&1 for j in range(14))
        R.extend([(0,1)+v,(1,7)+tuple(7*x for x in v)])
    oddidx=[tuple(bits(c)) for c in odd]
    def incidence(v):
        h,n,*l=v
        vals=[h,n-7*h,*l,*[sum(l[j] for j in js)-n for js in oddidx]]
        assert min(vals)>=0
        return sum(1<<j for j,x in enumerate(vals) if x==0)
    A=list(map(incidence,R))
    nf=16+len(odd)
    rem=set(range(14))
    peak=len(R)
    while rem:
        # Minimum opposite-sign pair product breaks ties by edge index.
        def score(t):
            pos=neg=0
            for v in R:
                x=v[2+t]-b[t]*v[0]
                pos+=x>0
                neg+=x<0
            return pos*neg,t
        t=min(rem,key=score)
        rem.remove(t)
        f=[v[2+t]-b[t]*v[0] for v in R]
        neg=[i for i in range(len(R)) if f[i]<0]
        pos=[i for i in range(len(R)) if f[i]>0]
        keep=[i for i in range(len(R)) if f[i]>=0]
        col=1<<nf
        B=[R[i] for i in keep]
        D=[A[i] | (col if not f[i] else 0) for i in keep]
        if neg and pos:
            rows=[bytearray((len(R)+7)//8) for _ in range(nf)]
            for i,a in enumerate(A):
                k,z=i//8,1<<(i%8)
                for j in bits(a):
                    rows[j][k]|=z
            rows=[int.from_bytes(row,'little') for row in rows]
            order=sorted(range(nf),key=lambda j:rows[j].bit_count())
            full=(1<<len(R))-1
            for i in neg:
                if monotonic()>deadline:
                    raise TimeoutError((14-len(rem),len(R),len(B)))
                ai=A[i]
                active=[j for j in order if ai>>j&1]
                for j in pos:
                    common=ai&A[j]
                    if common.bit_count()<14: continue
                    face=full
                    for a in active:
                        if common>>a&1:
                            face &= rows[a]
                            if face.bit_count()==2: break
                    if face.bit_count()!=2: continue
                    v=tuple(f[j]*x-f[i]*y for x,y in zip(R[i],R[j]))
                    g=reduce(gcd,v)
                    B.append(tuple(x//g for x in v))
                    D.append(common|col)
        R,A=B,D
        nf+=1
        peak=max(peak,len(R))
    assert len(set(R))==len(R)
    assert sum(v[0]==0 for v in R)==14+len(masks)
    for h,n,*l in R:
        assert n>=7*h and all(x>=y*h for x,y in zip(l,b))
        assert all(sum(l[j] for j in js)>=n for js in oddidx)
    return [v for v in R if v[0]],len(masks)+14,peak

start=monotonic()
print("previous module available:",module.is_file(),flush=True)
for p in sigs:
    try:
        V,nr,peak=clipped(p,[1]*14,min(start+195,monotonic()+26))
    except TimeoutError as e:
        print("signature",p,"clipping stage/old rays/new rays",e,flush=True)
        if monotonic()>=start+195: break
        continue
    Path(f"cap8_clipped_{p}.json").write_text(json.dumps(V,separators=(',',':')))
    print("signature",p,"vertices",len(V),"recession rays",nr,"peak",peak,
          "distinct N/h",sorted({str(__import__('fractions').Fraction(v[1],v[0])) for v in V})[:25],
          "seconds",round(monotonic()-start,2),flush=True)
```
