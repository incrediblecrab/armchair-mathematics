```python
from fractions import Fraction as F
from collections import Counter
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Search quartics with TWO arbitrary positive real weights, not just small
# integer ratios. Do not assume the Boolean function is block-symmetric.
# Write A/8, B/8 for its two class singleton sums after input flips.
def shapes(a,b):
    U = [(i,j) for i in range(a+1) for j in range(b+1) if i+j<=4]
    cuts = {F(1)}
    for i,j in U:
        for k,l in U:
            if k!=i and (z:=F(j-l,k-i))>=1:
                cuts.add(z)
    cuts = sorted(cuts)
    samples = cuts + [(x+y)/2 for x,y in zip(cuts,cuts[1:])] + [cuts[-1]+1]
    out = set()
    for z in samples:  # z is the squared heavy/light weight ratio
        costs = [i*z+j for i,j in U]
        for T in set(costs):
            D = tuple(u for u,c in zip(U,costs) if c<=T)
            if max(i+j for i,j in D)!=4:
                continue
            # Otherwise a heavy or light coordinate is isolated in the odd
            # part; turn 8 reduces that case to a Boolean cubic.
            if not all(any(u[k] and sum(u)==3 for u in D) for k in (0,1)):
                continue
            out.add(D)
    return sorted(out)

def frontier(D,a,b):
    # Local granularity: only monomials containing the relevant coordinate
    # can contribute to its singleton. Thus 8*a_i is divisible by 2^(4-d_i)
    # where d_i is the largest allowed size containing that coordinate.
    sa,sb = [1<<(4-max(sum(u) for u in D if u[k])) for k in (0,1)]
    mx = [(i,j) for i,j in D if not any((k,l)!=(i,j) and k>=i and l>=j for k,l in D)]
    cross = {(1,1)}
    for i,j in mx:
        for k,l in mx:
            if k!=i and (z:=F(j-l,k-i))>=1:
                cross.add((z.numerator,z.denominator))
    tests = [(p,q,64*max(i*p+j*q for i,j in mx)) for p,q in cross]
    def hit(A,B):
        if A*A>64*max(i for i,j in mx):
            return True
        # Breakpoints r=sqrt(p/q), including r=1.
        for p,q,c in tests:
            h = c-A*A*p-B*B*q
            if h<0 or 4*A*A*B*B*p*q>h*h:
                return True
        # Within each smooth arc the only possible interior maximum is
        # r=Aj/(Bi). Test it against the actual maximum of all costs.
        for i,j in mx:
            p,q = A*j,B*i
            if q and p>=q and (A*p+B*q)**2>64*max(k*p*p+l*q*q for k,l in mx):
                return True
        return False
    def cap(n):
        return 8*sum(comb(n,k)*abs(n-2*k) for k in range(n+1))//(1<<n)
    prev = cap(b)+1
    for A in range(a*sa,cap(a)+1,sa):
        for B in range(b*sb,prev,sb):
            if hit(A,B):
                yield A,B
                prev = B
                break

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def system(a,b,D):
    # h=(1-f)/2 in 0/1 variables. M_ij = sum of its integer multilinear
    # coefficients on masks of bidegree (i,j). Each negative-output layer
    # count is a binomial linear form in M, between 0 and the layer size.
    # This retains the EVEN spectrum and the integer layer-count lattice.
    # Append small layer counts as branchable integer variables.
    cells = [(k,l) for k in range(a+1) for l in range(b+1)]
    Y = {u:[C(a-i,u[0]-i)*C(b-j,u[1]-j) for i,j in D] for u in cells}
    cap = {u:comb(a,u[0])*comb(b,u[1]) for u in cells}
    extra = [u for u in cells if cap[u]<=max(a,b) and u!=(0,0)]
    m = len(D)+len(extra)
    lo,hi = [],[]
    for i,j in D:
        t = comb(a,i)*comb(b,j)*(1<<max(0,i+j-1))
        lo.append(-t if i+j else 0)
        hi.append(t)
    lo += [0]*len(extra)
    hi += [cap[u] for u in extra]
    rows,rhs = [],[]
    def add(row,k):
        rows.append(row)
        rhs.append(k)
    for u in cells:
        r = Y[u]+[0]*len(extra)
        add(r,cap[u]); add([-x for x in r],0)
        if u in extra:
            t = r.copy()
            t[len(D)+extra.index(u)] = -1
            add(t,0); add([-x for x in t],0)
    # f and -f(-x) have identical singleton coefficients and support costs.
    add([x+y for x,y in zip(Y[0,0],Y[a,b])]+[0]*len(extra),1)
    for k in (0,1):
        add([-u[k]*(1<<(4-sum(u))) for u in D]+[0]*len(extra),0)
    M = np.array(rows,dtype=int)
    return (np.column_stack((M,-np.ones(len(rows)))), M.astype(object),
            np.array(rhs,dtype=int), np.array(lo),np.array(hi),len(D))

def solve(sys,A,B,limit,deadline):
    H,M,rhs,l,h,dim = sys
    rhs = rhs.copy()
    rhs[-2:] = [-A,-B]
    obj = np.r_[np.zeros(len(l)),1.]
    todo = [(l,h)]
    nodes = 0
    while todo and nodes<limit and monotonic()<deadline:
        low,high = todo.pop()
        nodes += 1
        res = linprog(obj,A_ub=H,b_ub=rhs,bounds=list(zip(low,high))+[(0,None)],
                      method="highs")
        if not res.success:
            return "numerical",nodes,None
        if res.fun>1e-8:
            # Farkas separation verified in Python integers over this entire
            # branch box, not an infeasibility conclusion from floating point.
            y = np.array([max(0,round(-float(v)*(1<<42))) for v in res.ineqlin.marginals],
                         dtype=object)
            g = y@M
            lb = sum(int(t)*int(v if t>=0 else w) for t,v,w in zip(g,low,high))
            if lb>sum(int(t)*int(v) for t,v in zip(y,rhs)):
                continue
            return "numerical",nodes,None
        x = res.x[:-1]
        z = np.rint(x).astype(int)
        if (low<=z).all() and (z<=high).all() and (M@z<=rhs).all():
            return "integer layers",nodes,tuple(map(int,z[:dim]))
        frac = abs(x-z)
        js = [i for i in range(len(x)) if frac[i]>1e-7 and low[i]<high[i]]
        if not js:
            return "numerical",nodes,None
        i = min(js,key=lambda j:(high[j]-low[j],-frac[j]))
        p = int(np.floor(x[i]))
        assert low[i]<=p<high[i]
        h1,l2 = high.copy(),low.copy()
        h1[i],l2[i] = p,p+1
        todo.extend([(low,h1),(l2,high)])
    return ("budget" if todo else "excluded"),nodes,None

start = monotonic()
for n in range(7,13):
    stats = Counter()
    examples = {}
    deadline = min(start+250,monotonic()+65)
    for a in range(1,n):
        b = n-a
        for D in shapes(a,b):
            stats["shapes"] += 1
            targets = list(frontier(D,a,b))
            if not targets:
                continue
            sys = system(a,b,D)
            for A,B in targets:
                st,k,v = solve(sys,A,B,180,deadline)
                stats[st] += 1
                stats["nodes"] += k
                if st!="excluded":
                    mx = tuple(u for u in D if not any(w!=u and w[0]>=u[0] and w[1]>=u[1]
                                                       for w in D))
                    examples.setdefault(st,(a,b,mx,A,B,v))
    print("n",n,dict(stats),"first surviving targets and aggregate Mobius vectors",
          examples,flush=True)
    if monotonic()>start+245:
        break
```
