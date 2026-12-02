```python
from fractions import Fraction as F

# Prove a tail in h, then fill the finite gap up to that tail. Quantities
# mu and V refer to the mean and variance of the row sums of D/n.
def tail(b, r, h, kind):
    d = (b+1 if kind == "root" else b) - r
    N = r*b**(h-1)  # lower bound on the common order
    if kind == "root":
        M = F(d, r*(b*b-1))
        E = (d*(h+F(1,r)) + 2*h)/((b-1)*N)
    else:
        M = F(d*(b-1), b**3)
        E = F(d,N) + F(2*h,(b-1)*N)

    # For A=E[h-depth] and S=sum_e (subtree_size/n)^2, mu=2(h-A-S).
    # At depth k, Cauchy gives S_C(k) >= 1/cap_k - 2/((b-1)n),
    # cap_k=(b+1)b^(k-1); regularity gives S_T(k) <= 1/width_T(k).
    # In the root case A_C-A_T=d*(U-h)/((b-1)n), U=(b^h-1)/(b-1).
    # In the fringe case A_C-A_T=(b+1)b^(h-3)d/n, and the sum of
    # 1/width_T(k)-1/cap_k is d/(r*b^(h-1)). Thus mu_T-mu_C>=2(M-E).
    L = F(b,r*(b-1))
    EZ = F(b+1,r*(b-1))
    EZ2 = F((b+1)**2,r*(b-1)**2)
    # For C, Z=h-depth, J=sum_{ancestral edges} subtree_size/n.
    # J<=L because successive subtree capacity bounds decrease by b,
    # and n>=r*U. P(Z>=j)<=(b+1)/(rb)*b^(1-j), giving EZ and EZ2.
    # A row sum of D/n is a constant minus Z+2J, so its variance is
    # at most E[(Z+2J-L)^2] <= V. Also E[Z]<=2 and J<=2 since C is
    # full through h-1, so mu_C>=2h-8.
    V = EZ2 + 2*L*EZ + L*L
    # D is negative semidefinite on 1-perp by its edge-cut expansion.
    # Compression relative to the constant unit vector yields
    # rho(C)/n <= (mu_C+sqrt(mu_C^2+4V))/2 <= mu_C+V/mu_C.
    # rho(T)/n >= mu_T. This lower bound increases for all h>=5.
    return 2*(M-E)-V/(2*h-8)

def distance_operator(par, mult):
    count, depth = [1], [0]
    for i,p in enumerate(par[1:],1):
        count.append(count[p]*mult[i])
        depth.append(depth[p]+1)
    moment = [w*j for w,j in zip(count,depth)]
    def apply(x):
        mass = x.copy()
        for i in range(len(x)-1,0,-1):
            mass[par[i]] += mult[i]*mass[i]
        total = mass[0]
        y = [sum(w*z for w,z in zip(moment,x))]
        for i,p in enumerate(par[1:],1):
            y.append(y[p]+total-2*mass[i])
        return y
    return sum(count),len(par),apply

def trees(b,r,h,kind):
    branch = [b+1]+[b]*(h-1)
    branch[0 if kind == "root" else h-2] = r
    T = distance_operator([-1]+list(range(h)),[1]+branch)
    n = T[0]
    last = n-(1+(b+1)*(b**(h-1)-1)//(b-1))
    assert 0 < last <= (b+1)*b**(h-1)
    par,mult = [-1],[1]
    def fill(p,j,m):
        if j == 1:
            if m:
                par.append(p)
                mult.append(m)
            return
        cap = b**(j-1)
        q,t = divmod(m,cap)
        for rep,k in ((q,cap),(int(t!=0),t),(b+int(p==0)-q-int(t!=0),0)):
            if rep:
                i = len(par)
                par.append(p)
                mult.append(rep)
                fill(i,j-1,k)
    fill(0,h,last)
    C = distance_operator(par,mult)
    assert C[0] == n
    return T,C

def bounds(x,y):
    i = j = 0
    for k in range(1,len(x)):
        if y[k]*x[i] < y[i]*x[k]:
            i = k
        if y[k]*x[j] > y[j]*x[k]:
            j = k
    return F(y[i],x[i]), F(y[j],x[j])

summary = {}
for kind in ("root","fringe"):
    cutoffs = []
    checked = 0
    max_power = 0
    for b in range(2,17):
        for d in range(1,b):
            r = b+int(kind=="root")-d
            H = 5
            while tail(b,r,H,kind) <= 0:
                H += 1
            cutoffs.append((H,b,r))
            # Heights 3..9 were already handled (b=2,h=3 excluded).
            for h in range(10,H):
                T,C = trees(b,r,h,kind)
                x,u = [1]*T[1],[1]*C[1]
                for k in range(24):
                    y,v = T[2](x),C[2](u)
                    tl,th = bounds(x,y)
                    cl,ch = bounds(u,v)
                    if tl > ch:
                        max_power = max(max_power,k)
                        break
                    if th < cl:
                        print("COUNTEREXAMPLE",kind,(b,h,r),"n",T[0],
                              "T upper",th,"separator",(th+cl)/2,"C lower",cl,
                              flush=True)
                        raise SystemExit
                    x,u = y,v
                else:
                    raise ArithmeticError(("unresolved",kind,b,h,r))
                checked += 1
    Hmax = max(cutoffs)[0]
    least = min(tail(b,r,Hmax,kind) for _,b,r in cutoffs)
    print(kind,"parameter pairs",len(cutoffs),"tail begins no later than",
          max(cutoffs),"(H,b,r); finite comparisons h>=10",checked,
          "largest k in x=D^k*1",max_power,
          "uniform lower gap / n at and beyond Hmax, rounded DOWN to units of 10^-9:",
          int(least*10**9), flush=True)
    summary[kind] = Hmax
print("unbounded-height conclusion: all b=2..16 and all admissible r,",
      "excluding only the stipulated b=2,h=3 examples")
```
