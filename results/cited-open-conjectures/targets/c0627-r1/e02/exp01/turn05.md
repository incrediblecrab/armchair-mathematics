```python
import base64, itertools, math, tempfile, time, zlib
from collections import Counter
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Treat the labeling of the bipartite support as an integer-solver variable.
# A pair of margins both divisible by q applies to all 400 labelings at once.
# A scalar q/2 distinguishes only the vertex carrying coefficient -2.
q, s = 8, 16
L, D, u = 6*q, s*(q-1)-(12*q-6), q-2
deadline = time.monotonic()+272
P = ((np.arange(32)[:,None] >> np.arange(5)) & 1).astype(np.int32)
W = [i.bit_count() for i in range(32)]
perms = list(itertools.permutations(range(5)))
maps = [tuple(sum(((m>>j)&1)<<i for i,j in enumerate(p)) for m in range(32))
        for p in perms]
def transpose(x):
    return tuple(sum(((v>>j)&1)<<i for i,v in enumerate(x)) for j in range(5))
def supports():
    seen = set()
    for x in itertools.combinations_with_replacement(range(32),5):
        if sum(W[i] for i in x)!=s or x in seen:
            continue
        orb = {tuple(sorted(f[v] for v in y)) for f in maps for y in (x,transpose(x))}
        seen.update(orb)
        w = sum(120//math.prod(math.factorial(k) for k in Counter(y).values()) for y in orb)
        yield x,w

def comps(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for z in comps(n-i,k-1):
                yield (i,*z)
labels = list(itertools.permutations(range(5),2))  # positions of 000 and 111
tables = {}
for a,b in labels:
    v = np.ones(5,dtype=np.int32); v[a]=-1; v[b]=-2
    for stage,ts in enumerate(((0,), (q//2,), tuple(i for i in range(1,q) if i!=q//2))):
        key = (stage, None if stage==0 else b if stage==1 else (a,b))
        if key in tables: continue
        rows = []
        for t in ts:
            w = v*t%q
            for z in comps((L-int(w.sum()))//q,5):
                rows.append(w+q*np.array(z,dtype=np.int32))
        tables[key] = np.array(rows)
stats = Counter()

def certificate(M, ab, cd):
    # Reorder to the exact A in the question, then enumerate by its coordinates.
    def perm(ab):
        a,b = ab
        return [a,*[i for i in range(5) if i not in ab],b]
    M = M[np.ix_(perm(ab),perm(cd))]
    assert M.sum()==90 and np.count_nonzero(M)==16 and np.all((0<=M)&(M<=7))
    def margins(caps):
        out = []
        for a,b,c,d in itertools.product(*(range(int(h)+1) for h in caps[:4])):
            e=L-a-b-c-d
            if 0<=e<=caps[4] and all(x%q==0 for x in (c+d+e,b+d+e,b+c+e)):
                out.append((a,b,c,d,e))
        return out
    R,C=margins(M.sum(1)),margins(M.sum(0))
    H=P@M; tab=bytearray()
    for r in R:
        for c in C:
            bad=np.flatnonzero(P@r > np.minimum(H,c).sum(axis=1))
            assert len(bad),(r,c)
            tab.append(int(bad[0]))
    print("VERIFIED ZERO",M.tolist(),len(R),len(C),
          "lexicographic R-major row-mask table",base64.b85encode(zlib.compress(tab,9)).decode(),
          flush=True)

class Timeout(Exception): pass
def close(x):
    E=P[list(x)]
    pos=np.flatnonzero(E.ravel())
    A=np.zeros((5,5),dtype=np.int32)
    A.flat[pos]=1<<np.arange(s,dtype=np.int32)
    masks=P@A@P.T
    sizes=P@E@P.T
    high=(q-1)*sizes
    worst=high-np.minimum(D,u*sizes)
    cache={}
    def tab(axis,lab,t):
        key=(t,None if t==0 else lab[1] if t==1 else lab)
        k=(axis,key)
        if k not in cache:
            vals=tables[key]
            deg=E.sum(1-axis)
            vals=vals[np.all(vals<=(q-1)*deg,axis=1)]
            order=np.argsort(np.abs(vals*s-L*deg).sum(axis=1),kind="stable")
            cache[k]=vals[order]@P.T
        return cache[k]

    def find(B,rs,cs,limit):
        rr=rs[np.all(rs<=B[:,31],axis=1)][:limit]
        if not len(rr): return None
        cc=cs[np.all(cs<=B[31,:],axis=1)][:limit]
        for c in cc:
            ub=L+(B-c).min(axis=1)
            ok=np.flatnonzero(np.all(rr<=ub,axis=1))
            if len(ok): return rr[ok[0]],c
        return None

    bits=[list(range(1+i*u,1+(i+1)*u)) for i in range(s)]
    base=CardEnc.atmost(lits=list(range(1,s*u+1)),bound=D,encoding=EncType.seqcounter)
    with Solver(name="g4",bootstrap_with=base.clauses) as sat:
        top=base.nv
        def var():
            nonlocal top
            top+=1
            return top
        for row in bits:
            for a,b in zip(row,row[1:]): sat.add_clause([-b,a])
        # Each axis has exactly one labeling. Half-scalar selectors are shared.
        sel=[[var() for _ in labels] for _ in range(2)]
        half=[[var() for _ in range(5)] for _ in range(2)]
        for axis in (0,1):
            sat.add_clause(sel[axis])
            for a,b in itertools.combinations(sel[axis],2): sat.add_clause([-a,-b])
            for i,(_,b) in enumerate(labels):
                sat.add_clause([-sel[axis][i],half[axis][b]])
            for b in range(5):
                sat.add_clause([-half[axis][b],*[sel[axis][i] for i,l in enumerate(labels) if l[1]==b]])
        gates={}
        def gate(m,h):
            assert 0<h<=u*m.bit_count()
            if m&(m-1)==0: return bits[m.bit_length()-1][h-1]
            k=m,h
            if k in gates:return gates[k]
            # One-way threshold totalizer. A true parent forces the indicated
            # sum even when its children were not previously introduced.
            z=gates[k]=var()
            end=(m.bit_length()+(m&-m).bit_length())//2
            left=m&((1<<end)-1); right=m^left
            assert left and right
            for i in range(max(1,h-u*right.bit_count()),min(h,u*left.bit_count()+1)+1):
                cl=[-z]
                if i<=u*left.bit_count():cl.append(gate(left,i))
                if h-i+1<=u*right.bit_count():cl.append(gate(right,h-i+1))
                sat.add_clause(cl)
            return z

        visits=0
        while True:
            if time.monotonic()>deadline: raise Timeout
            sat.conf_budget(18000)
            res=sat.solve_limited()
            if res is None:continue
            if not res:return True
            truth=set(z for z in sat.get_model() if z>0)
            li=[next(i for i,j in enumerate(v) if j in truth) for v in sel]
            labs=[labels[i] for i in li]
            d=np.array([sum(v in truth for v in row) for row in bits])
            left=D-int(d.sum())
            for h in range(1,u+1):
                for i in np.flatnonzero(d<h)[:left]:
                    d[i]+=1;left-=1
                if not left:break
            M=(q-1)*E.copy()
            M.flat[pos]-=d
            assert not left and M.sum()==12*q-6
            cap=P@M@P.T
            solution=None
            for a,b in ((0,0),(0,1),(1,0),(1,1),(0,2),(2,0),(1,2),(2,1),(2,2)):
                rr,cc=tab(0,labs[0],a),tab(1,labs[1],b)
                z=find(cap,rr,cc,None)
                if z is None:continue
                for h in (D,(D+1)//2,max(1,D//4)):
                    probe=find(np.maximum(worst,cap-h),rr,cc,24)
                    if probe is not None:
                        z=probe;break
                solution=z
                break
            if solution is None:
                certificate(M,*labs)
                return False
            r,c=solution
            need=r[:,None]+c[None,:]-L
            bymask={}
            for i,j in zip(*np.where(need>worst)):
                m,h=int(masks[i,j]),int(high[i,j]-need[i,j]+1)
                bymask[m]=min(h,bymask.get(m,h))
            kept=[]
            for m,h in sorted(bymask.items(),key=lambda x:(x[1],-x[0].bit_count())):
                if not any((m&~n)==0 for n,_ in kept):kept.append((m,h))
            guards=[]
            for axis,stage in enumerate((a,b)):
                if stage==1:guards.append(-half[axis][labs[axis][1]])
                if stage==2:guards.append(-sel[axis][li[axis]])
            sat.add_clause(guards+[gate(m,h) for m,h in kept])
            visits+=1
            stats["pairs_%d%d"%(a,b)]+=1
            if not guards and not kept:return True

allgraphs=list(supports())
assert sum(w for _,w in allgraphs)==math.comb(25,s)
print("q",q,"support",s,"unlabeled bipartite graphs",len(allgraphs),flush=True)
closed=weight=0
for i,(x,w) in enumerate(allgraphs):
    try:
        if not close(x):break
    except Timeout:
        print("PARTIAL next_graph",i,"row masks",x,"closed_graphs",closed,
              "closed_labeled_supports",weight,"pair constraints",dict(stats),flush=True)
        break
    closed+=1;weight+=w
    if closed%50==0:print("progress",closed,weight,flush=True)
else:
    print("EXHAUSTED",q,s,closed,weight,dict(stats),flush=True)
```
