```python
from math import comb

def C3(x):
    return x*(x-1)*(x-2)//6

# Intersect an integer interval with A+j*d > 0, including strict endpoints.
def positive(lo, hi, A, d):
    if d > 0:
        lo = max(lo, (-A)//d + 1)
    elif d < 0:
        hi = min(hi, (A-1)//(-d))
    elif A <= 0:
        return 1, 0
    return lo, hi

def screen(q, umax):
    s, m, n = q*q+1, q+1, q*(q+1)
    N = s*m                        # planes; s spread lines, s*n ordinary lines
    stats = dict(weights=0, numerical_j=0, capacity_j=0, uniform_hits=0)
    examples, closest = [], None
    for u in range(1, umax+1):
        a = s*u
        # {p,P} implies c_P >= u+q*v. Summing {p,l} inequalities
        # on an ordinary l implies (q+1)(u+q*v) <= a+q*v.
        for v in range(1, (q-1)*u//q+1):
            W2 = u*u+n*v*v
            W3 = u**3+n*v**3
            T = comb(u,2)+n*comb(v,2)
            # V=D^3; Q=-chi(-D). Blow up dual points (plane flats)
            # first, then strict lines with normal bundle O(-q)^2.
            V0 = a**3-3*a*s*W2-2*q*s*W3
            Q0 = C3(a-1)+(1-a)*s*T-2*q*s*(C3(u+1)+n*C3(v+1))
            def Vp(c): return 3*c*W2-c**3
            def Qp(c): return c*T-C3(c)
            for b in range(u+q*v, (a+q*v)//m+1):
                Vb, Qb = V0+N*Vp(b), Q0+N*Qp(b)
                stats["uniform_hits"] += int(Vb>0 and Qb<0)
                for B in range(b+1, a+q*v-q*b+1):
                    stats["weights"] += 1
                    h = B-b
                    dV, dQ = Vp(B)-Vp(b), Qp(B)-Qp(b)
                    lo, hi = positive(1, N-1, Vb, dV)
                    lo, hi = positive(lo, hi, -Qb, -dQ) if lo<=hi else (1,0)
                    stats["numerical_j"] += max(0, hi-lo+1)
                    # {p,l}: at most ku or kv heavy planes through l.
                    ku = min(m, (a+q*u-m*b)//h)
                    kv = min(m, (a+q*v-m*b)//h)
                    # Count heavy-plane incidences by line type, then count
                    # the other heavy planes meeting any fixed heavy plane.
                    cap = min(N-1, s*ku, s*kv, ku+n*(kv-1))
                    hi = min(hi, cap)
                    stats["capacity_j"] += max(0, hi-lo+1)
                    if lo<=hi and len(examples)<6:
                        examples.append((u,v,b,B,lo,hi,Vb+lo*dV,Qb+lo*dQ))
                    l,r = positive(1,cap,Vb,dV)
                    if l<=r:
                        j = r if dQ<0 else l
                        row = (Qb+j*dQ,u,v,b,B,j,Vb+j*dV)
                        if closest is None or row<closest:
                            closest = row
    print("q,umax",q,umax,stats,
          "examples (u,v,b,B,jmin,jmax,Vminj,Qminj)",examples,
          "minimum after capacities (Q,u,v,b,B,j,V)",closest)

for q,umax in [(2,48),(3,24),(4,16),(5,12),(7,8)]:
    screen(q,umax)
```
