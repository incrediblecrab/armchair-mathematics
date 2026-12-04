```python
from math import comb

def C3(z):
    return z*(z-1)*(z-2)//6

def split_screen(q, U, W):
    # S0 has weight w; the q^2 remaining spread lines have weight u.
    # An ordinary line has weight x if it meets S0, and y otherwise.
    # First test plane weights constant on each of the two incidence types:
    # A on planes through S0, C on planes transverse to S0.
    m, n = q+1, q*(q+1)
    NA, NC = m, q*q*m
    lineN = (1, q*q, q*m*m, q*q*(q*q-1))
    inA = (1, 0, n, 0)
    inC = (0, 1, m, n-m)
    assert all(NA*i+NC*j == m*k for i,j,k in zip(inA,inC,lineN))
    weights = tested = big = neg = hits = zero = 0
    best, examples = None, []
    for u in range(1,U+1):
        for w in range(W+1):
            a = w+q*q*u
            # Empty flag: spread-block masses equal their line weights.
            # Average the ordinary-line mass separately over the two types.
            for x in range((w+q*u)//m+1):
                for y in range(u+1):
                    if x==y==0 or (w==u and x==y):
                        continue
                    # {p,P}: c_P dominates the sum on each pencil in P.
                    Amin = max(w+q*x, m*x)
                    Cmin = max(m*x, u+x+(q-1)*y, x+q*y)
                    # {p,L}: sum of planes on L <= a+q*weight(L).
                    # Empty flag: also bound A and C by average plane mass.
                    Amax = min((a+q*w)//m, w+q*q*u//m, a+q*x-q*Cmin)
                    Cmax = min((a+q*min(u,y))//m, w//m+q*u)
                    if Amin>Amax or Cmin>Cmax:
                        continue
                    weights += 1
                    ws = (w,u,x,y)
                    def dot(mult, f):
                        return sum(k*f(z) for k,z in zip(mult,ws))
                    sq = lambda z:z*z
                    t2 = lambda z:z*(z-1)//2
                    V0 = a**3-3*a*dot(lineN,sq)-2*q*dot(lineN,lambda z:z**3)
                    Q0 = C3(a-1)+(1-a)*dot(lineN,t2)-2*q*dot(lineN,lambda z:C3(z+1))
                    SA,SC = dot(inA,sq),dot(inC,sq)
                    TA,TC = dot(inA,t2),dot(inC,t2)
                    cv = [(NC*(3*c*SC-c**3), NC*(c*TC-C3(c))) for c in range(Cmin,Cmax+1)]
                    for A in range(Amin,Amax+1):
                        va = V0+NA*(3*A*SA-A**3)
                        qa = Q0+NA*(A*TA-C3(A))
                        stop = min(Cmax,(a+q*x-A)//q)
                        for C in range(Cmin,stop+1):
                            vC,qC = cv[C-Cmin]
                            V,Q = va+vC, qa+qC
                            tested += 1
                            neg += (Q<0)
                            if V<=0:
                                continue
                            big += 1
                            zero += (Q==0)
                            row = (Q,V,u,w,x,y,A,C)
                            if best is None or row<best:
                                best=row
                            if Q<0:
                                hits += 1
                                if len(examples)<5:
                                    examples.append(row)
    print("q,U,W",q,U,W,"line tuples,divisors,V>0,Q<0,joint,Q=0 with V>0:",
          weights,tested,big,neg,hits,zero,"min (Q,V,u,w,x,y,A,C)",best,
          "joint examples",examples,flush=True)

for args in [(2,24,48),(3,12,30),(4,8,24),(5,6,20),(7,4,16)]:
    split_screen(*args)
```
