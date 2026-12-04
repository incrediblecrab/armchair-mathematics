```python
from pathlib import Path
import sys, json

work = Path("ktt_faces_c18bc9yn").resolve()
sys.path.insert(0, str(work))
src = r'''
from itertools import product
from functools import cache
from collections import Counter
import sympy as S
from sympy.matrices.normalforms import hermite_normal_form
from faces import dot, rank_function, kernel_lattice

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def module(rays, rows):
    # At height one, each nonforced integral slack must be strictly positive.
    # In a triangulation this is the union of the relatively open simplicial
    # cells not contained in any proper facet. Subtract integral ray multiples
    # inside each cell, reducing its coefficients to (0,1].
    full = (1 << len(rays))-1
    masks = set()
    for r in rows:
        vals = [dot(r,v) for v in rays]
        assert min(vals) >= 0
        m = sum(1<<j for j,z in enumerate(vals) if z==0)
        if m != full:
            masks.add(m)
    def maximal(ms):
        return sorted(m for m in ms if not any(m!=n and m&n==m for n in ms))
    facets = maximal(masks)
    rank = rank_function(rays)
    @cache
    def triang(m):
        if m.bit_count()==rank(m):
            return (m,)
        p = m & -m
        ff = maximal({f&m for f in facets if f&m != m})
        assert ff and all(rank(f)==rank(m)-1 for f in ff)
        return tuple(sorted({p|s for f in ff if not f&p for s in triang(f)}))
    top = triang(full)
    cells = set()
    for s in top:
        assert s.bit_count()==rank(full)
        z=s
        while z:
            if all(z&f!=z for f in facets):
                cells.add(z)
            z=(z-1)&s
    candidates=set()
    indices=Counter()
    for cell in sorted(cells):
        V=S.Matrix([rays[j] for j in bits(cell)])
        H=hermite_normal_form(V)
        k=V.rows
        assert H.shape==(k,k)
        ds=[int(H[i,i]) for i in range(k)]
        D=int(S.prod(ds))
        indices[k,D]+=1
        if D==1:
            candidates.add(tuple(map(int,[sum(V.col(j)) for j in range(V.cols)])))
            continue
        # An admissible coefficient vector a satisfies H.T*a integral.
        # Representatives z modulo H.T*Z^k run through the diagonal box.
        N=(D*H.T.inv()).applyfunc(int)
        assert H.T*N==D*S.eye(k)
        cellpts=set()
        for z in product(*(range(d) for d in ds)):
            w=[int(a)%D or D for a in N*S.Matrix(z)]
            x=V.T*S.Matrix(w)
            assert all(int(a)%D==0 for a in x)
            cellpts.add(tuple(int(a)//D for a in x))
        assert len(cellpts)==D
        candidates.update(cellpts)
    # Differences are feasible height-zero elements iff every slack is >=0.
    slacks={v:tuple(dot(r,v) for r in rows) for v in candidates}
    keep=[]
    for v in sorted(candidates,key=lambda x:(sum(slacks[x]),x)):
        s=slacks[v]
        if not any(all(a<=b for a,b in zip(slacks[u],s)) for u in keep):
            keep.append(v)
    return keep,dict(top=len(top),cells=len(cells),candidates=len(candidates),
                     indices=sorted((k,d,n) for (k,d),n in indices.items()))

def projection(data):
    V,P=S.Matrix(data['V']),S.Matrix(data['P'])
    piv=list(V.T.rref()[1])
    T=V[piv,:].inv()*P[piv,:]
    assert V*T==P and all(a.is_Integer for a in T)
    return T

def fiber2(A,rays,T):
    eq=[a for a in A if all(dot(a,v)==0 for v in rays)]
    K=kernel_lattice(S.Matrix(eq+T.T.tolist()))
    assert K.cols==2
    AK=[tuple(map(int,r)) for r in (S.Matrix(A)*K).tolist()]
    def count(anchor,M):
        # Every integral hive at this boundary is M*anchor + K*(x,y).
        # Eliminate y over the reals to bound x; count the integral y exactly.
        best={}
        for row,(a,b) in zip(A,AK):
            c=M*dot(row,anchor)
            assert c>=0
            if (a,b) not in best or c<best[a,b]:
                best[a,b]=c
        pos=[(a,b,c) for (a,b),c in best.items() if b>0]
        neg=[(a,b,c) for (a,b),c in best.items() if b<0]
        one=[(a,c) for (a,b),c in best.items() if b==0]
        for a,b,c in pos:
            one.extend((-v*a+b*u,-v*c+b*w) for u,v,w in neg)
        lo=max(-(c//a) for a,c in one if a>0)
        hi=min(c//(-a) for a,c in one if a<0)
        n=0
        for x in range(lo,hi+1):
            bot=max(-((a*x+c)//b) for a,b,c in pos)
            top=min((a*x+c)//(-b) for a,b,c in neg)
            n+=max(0,top-bot+1)
        return n
    return count

def run2(data):
    T=projection(data)
    V,A=data['V'],data['A']
    rec=[]
    for mask,b,d in data['targets']:
        if d!=2:
            continue
        rays=[V[j] for j in bits(mask)]
        gens,stats=module(rays,A)
        count=fiber2(A,rays,T)
        rr=[]
        for x in gens:
            p=tuple(map(int,S.Matrix(1,len(x),x)*T))
            c=count(x,1)
            assert c>0
            rr.append(dict(x=x,p=p,c=c))
            if c<=3:
                print("low generator",mask,p,"C(1..4)",[count(x,m) for m in range(1,5)],flush=True)
        best=min(rr,key=lambda r:(r['c'],r['p']))
        print("mask",mask,"base dim",b,"top/cells/candidates",
              (stats['top'],stats['cells'],stats['candidates']),
              "max cell index",max(i[1] for i in stats['indices']),
              "minimal generators",len(rr),"C(1) histogram",sorted(Counter(r['c'] for r in rr).items()),
              "smallest count witness (8 gaps, nu10)",best['p'],"C(2)",count(best['x'],2),flush=True)
        rec.append(dict(mask=mask,b=b,stats=stats,gens=rr))
    return rec
'''
(work/"modules.py").write_text(src)
import modules
data=json.loads((work/"2332.json").read_text())
rec=modules.run2(data)
(work/"2332-modules.json").write_text(json.dumps(rec))
```
