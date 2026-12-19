```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# Joint objective d*(220-P)-n*(2197-V). A hit requires this to be
# at least 221*d-2196*n. Split every plane term among its points and
# every line term between its endpoints, with their actual signs.
def mask(s): return sum(1<<(int(c)-1) for c in s)
def sub(s,t): return s&t==s
p=[1<<i for i in range(8)]
pairs=list(map(mask,("15","26","37","48")))
quads={s|t for s,t in combinations(pairs,2)}-{mask("1357")}
H=sorted(quads|{sum(t) for t in combinations(p,3) if not any(sub(sum(t),h) for h in quads)})
L=[s|t for s,t in combinations(p,2)]
def image(s,f):return sum(1<<f[i] for i in range(8) if s>>i&1)
aut=[f for f in permutations(range(8)) if {image(s,f) for s in quads}==quads]
def C2(t):return t*(t-1)//2
def C3(t):return t*(t-1)*(t-2)//6
slopes=[(1,0),(24,1),(18,1),(15,1),(13,1),(12,1),(11,1),(10,1),(9,1)]
scale=1200

def star(q,m):
    others=[s for s in p if s!=q]
    blocks=[h for h in H if h&q]
    J=[[i for i,s in enumerate(others) if h&s] for h in blocks]
    thru=[[j for j,inds in enumerate(J) if i in inds] for i in range(7)]
    k=[len(js) for js in thru]; nh=len(J)
    stab=[tuple(others.index(image(s,f)) for s in others) for f in aut if image(q,f)==q]
    seen=set()
    def gen(b):
        i=len(b)
        if i==7:
            if b in seen:return
            seen.update(tuple(b[j] for j in g) for g in stab)
            yield b;return
        ub=min([m,13-sum(b)]+[m-sum(b[l] for l in J[j] if l<i) for j in thru[i]])
        for t in range(ub+1): yield from gen(b+(t,))
    worst={};profiles=0
    for b in gen(()):
        profiles+=1
        Q=13-sum(b)
        d0=[sum(b[i] for i in I) for I in J]
        # Variables y_jt: residual height t on plane j with this mass;
        # omitted mass sits at t=0. z_i are point-interval weights.
        opts=[(j,t) for j,v in enumerate(d0) for t in range(1,min(Q,m-v)+1)]
        N=len(opts)
        A=np.zeros((1+2*nh+7,N+7),dtype=np.int64)
        rhs=np.array([Q]+[1]*nh+[0]*nh+[Q]*7,dtype=np.int64)
        A[0,N:]=1
        for j,I in enumerate(J):
            for i in I:A[1+nh+j,N+i]=-1
        for a,(j,t) in enumerate(opts):
            A[1+j,a]=1;A[1+nh+j,a]=t
            for i in J[j]: A[1+2*nh+i,a]=t
        up=np.array([1]*N+[Q]*7,dtype=np.int64)
        As=csr_matrix(A)
        # Keep largest incident line explicitly, including its type:
        # size of a line pencil distinguishes otherwise identical weights.
        M=max(b)
        cat=(M,k[b.index(M)]) if 2*M>m else (0,0)
        for u,(d,n) in enumerate(slopes):
            def plane(j,x):return (12//(len(J[j])+1))*(d*C3(x)-n*x**3)
            lin=[6*(d*C2(x)-3*n*x*x) for x in b]
            base=sum(plane(j,x) for j,x in enumerate(d0))+sum(
                lin[i]*Q+6*(-d*C2(x)+(k[i]-1)*(n*x**3-d*C3(x))) for i,x in enumerate(b))
            cost=np.array([plane(j,d0[j]+t)-plane(j,d0[j])-t*sum(lin[i] for i in J[j])
                           for j,t in opts]+[0]*7,dtype=np.int64)
            if np.any(cost>0):
                r=linprog(-cost,A_ub=As,b_ub=rhs,bounds=(0,None),method="highs")
                assert r.success
                lam=np.maximum(0,np.rint(-scale*r.ineqlin.marginals)).astype(np.int64)
                # Feasible dual plus exact upper-bound charges for residuals.
                add=int(lam@rhs+np.maximum(0,scale*cost-lam@A)@up)
            else:add=0
            value=base*scale+add
            key=(cat,u)
            if key not in worst or value>worst[key]:worst[key]=value
    return worst,profiles

# All lines with height > m/2 form a matching; coplanar pairs cannot
# both occur. Pack the matching on [empty,E]. Enumerate without fixing
# marks, then use the best common supporting direction for its 8 stars.
kL={i:sum(sub(i,h) for h in H) for i in L}
cop={i:{j for j in L if any(sub(i|j,h) for h in H)} for i in L}
def test(m):
    W={};counts=[]
    for q in (1,2):
        W[q],ct=star(q,m);counts.append(ct)
    orbit={s:(1 if s&mask("1357") else 2) for s in p}
    ia=[{i:image(i,f) for i in L} for f in aut]
    seen=set(); accepted=Counter(); rej=Counter(); left={}; total=0
    def visit(A,start,used,load):
        nonlocal total
        key=tuple(A)
        if key not in seen:
            orb={tuple(sorted(((f[i],b) for i,b in A),key=lambda a:L.index(a[0]))) for f in ia}
            seen.update(orb);total+=1
            cat={s:next(((b,kL[i]) for i,b in A if i&s),(0,0)) for s in p}
            bounds=[sum(W[orbit[s]][cat[s],u] for s in p) for u in range(len(slopes))]
            margins=[Fraction(B,12*scale)-(221*d-2196*n) for B,(d,n) in zip(bounds,slopes)]
            sig=tuple(sorted((b for i,b in A),reverse=True))
            if min(margins)<0:rej[sig]+=1
            else:
                accepted[sig]+=1
                if sig not in left or margins[0]>left[sig][0]:
                    left[sig]=(margins[0],A.copy(),min(margins))
        for j in range(start,len(L)):
            i=L[j]
            if i&used or any(i in cop[l] for l,b in A):continue
            for b in range(m//2+1,min(m,13-load)+1):
                visit(A+[(i,b)],j+1,used|i,load+b)
    visit([],0,0,0)
    print("m",m,"star profiles",counts,"heavy matching orbits",total,
          "jointly excluded",sum(rej.values()),"remaining",sum(accepted.values()),flush=True)
    print("remaining spectrum -> [orbit count, largest unweighted excess, example matching]",
          [(sig,accepted[sig],str(v[0]),[(''.join(str(j+1) for j in range(8) if i>>j&1),b) for i,b in v[1]])
           for sig,v in sorted(left.items())],flush=True)
for m in (4,5):test(m)
```
