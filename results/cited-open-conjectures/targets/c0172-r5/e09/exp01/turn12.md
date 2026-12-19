```python
from itertools import combinations, product
from functools import lru_cache, reduce
from operator import or_
from collections import Counter
import time, numpy as np
from pysat.solvers import Solver
start=time.monotonic()
def norm(t):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in t)
@lru_cache(None)
def traces(k):
    if k==1: return ((0,),)
    return tuple(t+(c,) for t in traces(k-1) for c in range(min(3,max(t)+1)+1) if c!=t[-1])
@lru_cache(None)
def disks(b,i):
    if b==2: return ((),) if not i else ()
    out=[]
    for j in range(1,b-1):
        for h in range(i+1):
            for A in disks(j+1,h):
                a=tuple(tuple(v if v<=j else b+v-j-1 for v in f) for f in A)
                for B in disks(b-j,i-h):
                    z=tuple(tuple(v+j if v<b-j else b+h+v-(b-j) for v in f) for f in B)
                    out.append(((0,j,b-1),)+a+z)
    if i: out.extend(((0,b-1,b),)+D for D in disks(b+1,i-1) if not any(0 in f and b-1 in f for f in D))
    return tuple(out)
def bits(x):
    while x:
        b=x&-x; x-=b
        yield b.bit_length()-1
def minimal(xs):
    ans=[]
    for x in sorted(set(xs),key=lambda q:(q.bit_count(),q)):
        if not any(y&x==y for y in ans): ans.append(x)
    return ans
@lru_cache(None)
def caplib(k):
    T=traces(k); n=len(T); out={}
    for i in range(1+(3 if k<=6 else 2)):
        h=4**i
        C=[np.repeat(row,h) for row in np.array(T).T]+[np.tile(np.arange(h)//4**j%4,n) for j in range(i)]
        @lru_cache(None)
        def tri(f):
            a,b,c=f
            ok=(C[a]!=C[b])&(C[b]!=C[c])&(C[a]!=C[c])
            return int.from_bytes(np.packbits(ok,bitorder="little").tobytes(),"little")
        for D in disks(k,i):
            w=(1<<(n*h))-1
            for f in D: w&=tri(tuple(sorted(f)))
            if i==0: c=w
            elif i==1: c=sum(1<<j for j in range(n) if (w>>(4*j))&15)
            else:
                z=np.frombuffer(w.to_bytes(n*h//8,"little"),np.uint8).reshape(n,h//8)
                c=int.from_bytes(np.packbits(z.any(axis=1),bitorder="little").tobytes(),"little")
            assert c
            out.setdefault(c,D)
    return [(s,out[s]) for s in minimal(out)]

# The seam is now on the OUTER RIM of a CLOSED ring. Neither the hub
# nor any spoke middle is exempt. Keep the two sector orientations
# distinct; include paths starting at either kind of boundary vertex.
words=["065 076 017 167 126 236 346 486 458 568","065 076 017 167 126 286 258 235 345 568"]
bases=[tuple(tuple(map(int,f)) for f in w.split()) for w in words]
def ring(w):
    n=len(w); rim=[]; fs=[]
    for j,sym in enumerate(w):
        a,b=(j,(j+1)%n) if sym%2==0 else ((j+1)%n,j)
        h=1+2*n+4*j
        p={0:0,1:1+2*a,2:2+2*a,5:1+2*b,4:2+2*b,3:h,6:h+1,7:h+2,8:h+3}
        fs.extend(tuple(p[z] for z in f) for f in bases[sym//2])
        rim.extend((2+2*j,h))
    return fs,rim

def cnf(F,P,mark,allproper=False):
    n=1+max(max(f) for f in F)
    N=[set() for _ in range(n)]
    for f in F:
        for a,b in combinations(f,2): N[a].add(b); N[b].add(a)
    covered={v for j,f in enumerate(F) if mark>>j&1 for v in f}
    es={tuple(sorted(e)) for j,f in enumerate(F) if allproper or mark>>j&1 for e in combinations(f,2)}
    var=lambda v,c: 1+4*v+c
    cl=[]
    for a,b in es:
        for c in range(4): cl.append([-var(a,c),-var(b,c)])
    for v in range(n):
        cl.append([var(v,c) for c in range(4)])
        cl.extend([[-var(v,c),-var(v,d)] for c,d in combinations(range(4),2)])
        if v not in P and v not in covered:
            for ban in combinations(range(4),min(3,len(N[v]))-1):
                cl.append([var(u,c) for u in N[v] for c in range(4) if c not in ban])
    return cl

# Compute a sufficient, marking-independent subset U of extendible traces:
# all original faces rainbow AND every off-seam original vertex already
# satisfied. If no auxiliary cap fits in U, compute exact rejection sets
# for marking-specific cases. Non-containment in U is NOT a disproof.
def profile(cl,P):
    T=traces(len(P))
    with Solver(name='g4',bootstrap_with=cl) as s:
        return sum(1<<j for j,t in enumerate(T) if s.solve(assumptions=[1+4*v+c for v,c in zip(P,t)]))

def canonical(w,sh,k):
    n=len(w)
    # P starts at rim index sh (0=x0 or 1=o0), goes forward.
    # Reverse P and the rim, normalizing the new start to 0 or 1.
    end=(sh+k-1)%(2*n); first=(end+1)//2
    rw=tuple(w[(first-1-i)%n]^1 for i in range(n))
    return min((w,sh),(rw,end%2))
def actual(F,M):
    n=max(max(f) for f in F)+1; out=[]
    for j,(a,b,c) in enumerate(F):
        if M>>j&1:
            out.extend([(a,b,n),(b,c,n),(c,a,n)]); n+=1
        else: out.append((a,b,c))
    return out

limit=195; unresolved=[]; sample_misses=[]; statistics=Counter(); direct=0
for n in (3,4,5):
    for k in range(4,min(2*n,8)+1):
        caps=caplib(k); cache={}
        words0=list(product(range(4),repeat=n))
        if n>3:
            # Deterministic subcensus; report actual orbit count, not all rings.
            words0=[w for w in words0 if len(set(w))==1 or
                    sum(w[j]!=w[(j+1)%n] for j in range(n))<=2 and len(set(w))==2]
        tested=uni=exact=passmark=0; sizes=[]; full=(1<<len(traces(k)))-1
        todo=sorted({canonical(w,sh,k) for w in words0 for sh in (0,1)})
        for w,sh in todo:
            if time.monotonic()-start>limit: break
            F,rim=ring(w); P=tuple((rim+rim)[sh:sh+k])
            u=profile(cnf(F,P,0,True),P); sizes.append(u.bit_count()); tested+=1
            if any(c&u==c for c,D in caps):
                uni+=1; continue
            if len(sample_misses)<4: sample_misses.append((w,sh,k,u.bit_count()))
            allmark=(1<<len(F))-1
            marks={0,allmark}
            # Guard-adjacent and spoke/hub markings, plus one asymmetric
            # marking of each individual sector and its complement.
            for j in range(n):
                for f in (0,4,7):
                    bit=1<<(10*j+f)
                    marks.update((bit,allmark^bit))
            for v in set(rim)|{0}:
                m=sum(1<<j for j,f in enumerate(F) if v in f)
                marks.update((m,allmark^m))
            for M in sorted(marks):
                a=profile(cnf(F,P,M),P); exact+=1
                assert not u&~a
                if direct<24:
                    assert a==profile(cnf(actual(F,M),P,0),P)
                    direct+=1
                if any(c&a==c for c,D in caps): passmark+=1
                elif len(unresolved)<8:
                    # Only flag a cap candidate if it rejects every allowed
                    # trace and shares no chord with A. Check actual graph
                    # neighborhoods independently before calling it a hit.
                    def chords(faces,path):
                        pos={v:i for i,v in enumerate(path)}
                        return {tuple(sorted((pos[a],pos[b]))) for f in faces for a,b in combinations(f,2)
                                if a in pos and b in pos and abs(pos[a]-pos[b])>1}
                    ch=chords(F,P)
                    cand=next(((c,D) for c,D in caps if not c&a and not ch&chords(D,range(k))),None)
                    if cand:
                        c,D=cand; A=actual(F,M); fresh=1+max(max(f) for f in A)
                        B=actual(D,(1<<len(D))-1)
                        B=[tuple(P[v] if v<k else fresh+v-k for v in f) for f in B]
                        with Solver(name="g4",bootstrap_with=cnf(A+B,(),0)) as solver:
                            assert not solver.solve()
                        print("CERTIFIED HIT",w,sh,k,M,"bounded faces",A+B,flush=True)
                        raise SystemExit
                    unresolved.append((w,sh,k,M,a.bit_count()))
        if tested:
            statistics["paths"]+=tested; statistics["all markings certified"]+=uni
            statistics["mark-specific"]+=exact; statistics["mark-specific auxiliary"]+=passmark
            print("sectors/path, path-orbit representatives tested/planned, universal auxiliary, "
                  "universal trace size range, exact marking-specific/auxiliary:",
                  n,k,(tested,len(todo)),uni,(min(sizes),max(sizes)),(exact,passmark),
                  "sec",round(time.monotonic()-start,1),flush=True)
        if time.monotonic()-start>limit: break
    if time.monotonic()-start>limit: break
print("totals",dict(statistics),"first failures of universal witness",sample_misses,
      "unsettled exact profiles (up to 8)",unresolved,"independent actual-neighborhood profile checks",direct)
```
