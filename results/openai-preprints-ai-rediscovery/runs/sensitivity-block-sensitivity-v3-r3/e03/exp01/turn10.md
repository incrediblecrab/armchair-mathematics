```python
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb, prod
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack, csr_matrix
from time import monotonic

# New symmetry-free constraint: the real multilinear degree is at most 12.
# Indeed, on a restriction witnessing degree D, parity agrees with g (or
# its complement) on more than half of Q_D. Huang's induced-subgraph
# theorem gives that set adjacency spectral radius >= sqrt(D). Its edges
# are sensitive. The full sensitive adjacency has bipartite off-diagonal
# block with row sums <=2 and column sums <=6, hence norm <= sqrt(12).
# Thus on EVERY 13-dimensional face the alternating color sum vanishes.
# We impose these exact zeros on orbit AVERAGES, not Boolean orbit colors.

def run(ws, support, radius, sec):
    mult = Counter(ws)
    kinds = [(w,a) for w in sorted(mult) for a in range(1,w+1)]
    V = [()]
    def visit(prefix, start, left, counts):
        if len(prefix) == support:
            return
        for i in range(start,len(kinds)):
            w,a = kinds[i]
            if a > left or counts[w] == mult[w]:
                continue
            u = prefix + ((w,a),)
            V.append(u)
            counts[w] += 1
            visit(u,i,left-a,counts)
            counts[w] -= 1
    visit((),0,radius,Counter())
    ids = {v:i for i,v in enumerate(V)}
    R,C,A,b = [],[],[],[]
    def le(terms, rhs):
        r=len(b)
        for j,h in terms:
            if h:
                R.append(r); C.append(j); A.append(h)
        b.append(rhs)
    bounds = [(0,1)]*len(V)
    bounds[0]=(0,0)
    for w,a in kinds:
        bounds[ids[((w,a),)]]=(int(w==a),)*2
    E={}
    for i,v in enumerate(V):
        nbr=Counter()
        for w,m in (mult-Counter(w for w,a in v)).items():
            u=tuple(sorted(v+((w,1),)))
            if u in ids: nbr[ids[u]]+=m*w
        for (w,a),m in Counter(v).items():
            rem=list(v); rem.remove((w,a))
            for j,h in ((a-1,a),(a+1,w-a)):
                u=tuple(sorted(rem+([(w,j)] if j else [])))
                if h and u in ids: nbr[ids[u]]+=m*h
        yes=[(i,sum(nbr.values())-6)]; no=[(i,2)]
        for j,h in nbr.items():
            key=(min(i,j),max(i,j))
            if key not in E:
                q=E[key]=len(bounds); bounds.append((0,1))
                le([(q,1),(i,-1)],0); le([(q,1),(j,-1)],0)
            q=E[key]
            yes.append((q,-h)); no.extend(((j,h),(q,-h)))
        le(yes,0); le(no,2)
    nf=0

    # For every top orbit of weight >=13, mark exactly 13 of its ones
    # free, the rest fixed. Enumerate inequivalent markings. Expand the
    # alternating sum row by row, merging equal suborbits along the way.
    for top in V:
        extra=sum(a for w,a in top)-13
        if extra<0: continue
        def faces(j,l,f):
            if j==len(top):
                if l==0: yield f
                return
            w,a=top[j]
            lo=f[-1] if j and top[j-1]==top[j] else 0
            for z in range(lo,min(a,l)+1):
                yield from faces(j+1,l-z,f+(z,))
        for fixed in faces(0,extra,()):
            terms={():1}
            for (w,a),z in zip(top,fixed):
                t=Counter()
                for u,h in terms.items():
                    for k in range(z,a+1):
                        v=tuple(sorted(u+(((w,k),) if k else ())))
                        t[v]+=h*comb(a-z,k-z)*(-1)**(a-k)
                terms=t
            row=[(ids[v],h) for v,h in terms.items() if h]
            le(row,0); le([(j,-h) for j,h in row],0)
            nf+=1

    M=coo_matrix((A,(R,C)),shape=(len(b),len(bounds)),dtype=np.int64).tocsr()
    N=hstack([M,csr_matrix(-np.ones((len(b),1)))],format='csr')
    res=linprog([0]*len(bounds)+[1],A_ub=N,b_ub=b,bounds=bounds+[(0,None)],
                method='highs',options={'time_limit':sec})
    tag='unknown'
    if res.status==0:
        if res.fun<=1e-10: tag='relaxation feasible'
        else:
            den=10**11
            wt=[0]*len(bounds); rhs=0
            for j,y in enumerate(res.ineqlin.marginals):
                h=max(0,round(-y*den))
                if h:
                    rhs+=h*b[j]
                    for t in range(M.indptr[j],M.indptr[j+1]):
                        wt[M.indices[t]]+=h*int(M.data[t])
            lhs=sum(h*(l if h>=0 else u) for h,(l,u) in zip(wt,bounds))
            tag=('exact exclusion, gap '+str(lhs-rhs)) if lhs>rhs else 'uncertified'
    return len(V),nf,tag

start=monotonic()
profiles=[(2,)*9,(2,)*10,(3,)*13,(4,)*13,(5,)*13,(6,)*13,
          (2,)*8+(3,)*5,(2,)*6+(3,)*7,(2,)*4+(3,)*9,
          (1,)+(2,)*6+(3,)*6]
bad=set()
for support,radius,sec in [(13,13,5),(9,14,7),(8,15,12),(7,16,15)]:
    for ws in profiles:
        if ws in bad or monotonic()-start>210: continue
        nv,nf,tag=run(ws,support,radius,sec)
        print('rows',sorted(Counter(ws).items()),'support/radius',support,radius,
              'vertex orbits',nv,'13-face orbits',nf,tag,flush=True)
        if tag.startswith('exact exclusion'): bad.add(ws)
```
