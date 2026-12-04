```python
import time, math
from collections import deque
from fractions import Fraction as F
from itertools import product
import numpy as np
import networkx as nx
from scipy.optimize import linprog

# Exact joint pricing oracle. A column records counts in the translation orbits
# of a single independent set, not independently chosen sets on the two caps.
class Wheel:
    def __init__(self, x, d, m):
        self.m = m
        self.names = ["H+", "H-"]
        self.edges = []
        G = nx.Graph()
        for i in range(4):
            self.names += [f"{s}{i}" for s in ("U","B","L")]
        for i in range(4):
            j = (i-d)%4
            # Endpoint type: 0,1,2 = current triple; 3,4,5 = next triple;
            # 6,7 = upper and lower hubs.
            for name,a,b,L in [
                ("r+",0,3,x[i]), ("e",1,4,x[12]), ("r-",2,5,x[j]),
                ("h+",6,0,x[4+i]), ("h-",7,2,x[4+j]),
                ("t+",0,1,x[8+i]), ("t-",2,1,x[8+j])]:
                k = len(self.names)
                self.names += [f"{name}{i}.{z}" for z in range(1,L)]
                self.edges.append((i,a,b,L,k))
                for cell in range(m):
                    v = 4*cell+i
                    ends = [(v,s) for s in range(3)] + [
                        ((v+1)%(4*m),s) for s in range(3)] + ["H+","H-"]
                    nx.add_path(G, [ends[a]] + [(v,name,z) for z in range(1,L)]
                                + [ends[b]])
        self.G = G
        self.K = K = len(self.names)
        self.total = np.array([1,1]+[m]*(K-2),dtype=np.int64)
        assert G.number_of_nodes() == self.total.sum()
        h,s,t = np.indices((4,8,8))
        E = [(s>>z)&1 for z in range(3)] + [(t>>z)&1 for z in range(3)]
        E += [h&1,(h>>1)&1]
        self.base = np.zeros((4,4,8,8,K),dtype=np.int8)
        self.ok = np.ones((4,4,8,8),dtype=bool)
        self.switch = []
        for i in range(4):
            for z in range(3):
                self.base[i,:,:,:,2+3*i+z] = E[z]
        for i,a,b,L,k in self.edges:
            for u,v in product(range(2),repeat=2):
                at = (E[a]==u)&(E[b]==v)
                if L==1:
                    if u and v: self.ok[i,at]=False
                    continue
                choices=[]
                for seq in product((0,1),repeat=L-1):
                    full=(u,)+seq+(v,)
                    if any(A*B for A,B in zip(full,full[1:])): continue
                    if any(not any(full[z-1:z+2]) for z in range(1,L)): continue
                    choices.append(seq)
                idx=(i,)+np.where(at)+(slice(k,k+L-1),)
                if len(choices)==1:
                    self.base[idx] = choices[0]
                else:
                    self.switch.append((idx,k,L-1,np.asarray(choices,dtype=np.int8)))

    def price(self,w,columns=False):
        V=self.base.copy()
        for idx,k,n,opts in self.switch:
            V[idx]=opts[(opts @ w[k:k+n]).argmax()]
        isint=np.issubdtype(w.dtype,np.integer)
        bad=-(1<<60) if isint else -np.inf
        T=V @ w
        T[~self.ok]=bad
        # The tree of argmaxes also reconstructs independent-set columns.
        def mul(P,Q):
            a,b=P[0][:,:,:,None],Q[0][:,None,:,:]
            vals=np.where((a==bad)|(b==bad),bad,a+b)
            return vals.max(axis=2),(P,Q,vals.argmax(axis=2))
        P=mul(mul((T[0],0),(T[1],1)),mul((T[2],2),(T[3],3)))
        R=None
        n=self.m
        while n:
            if n&1: R=P if R is None else mul(R,P)
            n//=2
            if n: P=mul(P,P)
        hub=np.array([0,w[0],w[1],w[0]+w[1]])
        scores=R[0].diagonal(axis1=1,axis2=2)+hub[:,None]
        if not columns: return tuple(scores.max(axis=1).tolist())
        def walk(tree,h,s,t,row):
            node=tree[1]
            if isinstance(node,int):
                row+=V[node,h,s,t]
            else:
                P,Q,mid=node
                v=mid[h,s,t]
                walk(P,h,s,v,row)
                walk(Q,h,v,t,row)
        new=[]
        for h,s in zip(*np.where(scores>1+1e-8)):
            row=np.zeros(self.K,dtype=np.int64)
            row[:2]=[h&1,(h>>1)&1]
            walk(R,h,s,s,row)
            assert abs(row@w-scores[h,s])<1e-6
            new.append(tuple(row.tolist()))
        return new

def oddg(G):
    adj=nx.to_dict_of_lists(G)
    best=len(G)+2
    for v in G:
        q=deque([(v,0)])
        dist={(v,0):0}
        while q:
            a,p=q.popleft()
            n=dist[a,p]+1
            if n>=best: continue
            for b in adj[a]:
                key=b,p^1
                if key==(v,1):
                    best=n
                    break
                if key not in dist:
                    dist[key]=n
                    q.append(key)
    return best if best<=len(G) else None

def exact_solve(g):
    rows=list(map(tuple,np.eye(g.K,dtype=np.int64).tolist()))
    known=set(rows)
    for it in range(1000):
        C=np.asarray(rows)
        res=linprog(-g.total,A_ub=C,b_ub=np.ones(len(C)),bounds=(0,None),method="highs")
        assert res.success,res.message
        add=set(g.price(res.x,True))-known
        if not add: break
        rows.extend(sorted(add))
        known.update(add)
    else: raise RuntimeError("cut limit")
    # Floating LP only selects witnesses. Check lower and upper bounds in Q.
    y=[F(float(z)).limit_denominator(10**7) for z in res.x]
    D=math.lcm(*(z.denominator for z in y))
    weights=[int(z*D) for z in y]
    gcd=math.gcd(*weights)
    weights=[a//gcd for a in weights]
    W=sum(int(n)*a for n,a in zip(g.total,weights))
    assert 0<W<2**55 and min(weights)>=0
    byhub=g.price(np.array(weights,dtype=np.int64))
    lo=F(W,max(byhub))
    active=[(row,F(float(-v)).limit_denominator(10**8)) for row,v in
            zip(rows,res.ineqlin.marginals) if v < -1e-11]
    # Averaging a column over its m translates gives identical coverage
    # at all vertices of each orbit. Scale by the smallest actual coverage.
    cov=[sum(lam*int(row[k]) for row,lam in active)/int(g.total[k]) for k in range(g.K)]
    assert min(cov)>0
    hi=sum(lam for row,lam in active)/min(cov)
    assert lo<=hi
    return lo,hi,W,byhub,[(name,w) for name,w in zip(g.names,weights) if w],it

motifs=[
 (1,3,2,1, 1,2,3,2, 1,1,2,1, 1),
 (1,1,1,1, 3,3,3,3, 1,1,1,4, 1),
 (3,1,1,2, 3,1,2,1, 1,1,1,1, 3)]
start=time.monotonic()
for m in (3,2,5):
    for ix,x in enumerate(motifs):
        for d in (0,1):
            if time.monotonic()-start>235: break
            g=Wheel(x,d,m)
            og=oddg(g.G)
            assert nx.check_planarity(g.G)[0] and og>=7
            lo,hi,W,byhub,weights,it=exact_solve(g)
            print("motif,m,d",ix,m,d,"n,og",len(g.G),og,
                  "exact chi" if lo==hi else "exact interval",lo,
                  "" if lo==hi else hi,"W,A[00,10,01,11]",W,byhub,"cuts rounds",it,flush=True)
            if m==3 and d==1: print("nonzero orbit weights",weights,flush=True)
```
