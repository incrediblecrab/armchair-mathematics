```python
from sympy.polys.rings import ring
from sympy import ZZ

P, u, v, w, z = ring("u,v,w,z", ZZ)
one = P.one

# Seek coefficient certificates valid over continuous parameter regions.
# k=s+c+w, where s is the number of exclusive labels, c the overlap.
# N/D=t. For c=0 feasibility requires s>=3; otherwise s>=1.
for clique in (0, 1):
    for shared in (False, True):
        s = u + (1 if shared else 3)
        c = v+1 if shared else P.zero
        k = s+c+w
        p = k-1
        h = s+2*c
        ns = s+4*c
        K = k-(1-clique)
        for region in ("all", "low", "high"):
            if region == "all":
                N,D = 1+z,one
            elif region == "low":
                N,D = 2+k*z,2+2*z  # 1 <= t <= k/2, closure
            else:
                N,D = k+2*z,2*one  # t >= k/2
            M = clique*(2*N-D)     # D times the number of hub neighbors per hub
            A = k*p*D+N*h
            B = h*((p+h)*D+M)+N*ns
            C = h*D+M
            E = K*(K*D+N)+N*s

            # Jensen on clique edges: R_CC >= k^2*p/(k*p+t*h).
            # AM-GM then Jensen on hub-clique edges:
            # R_CH >= 4*t*h^2/(h*(p+h+M/D)+t*ns).
            # The hub-hub contribution is exact.
            # The shifted odd root is at most k+d, d*(K+d)=ts.
            # Since d<=t, d>=ts/(K+t), so d<=ts*(K+t)/(K*(K+t)+ts).
            # F is the lower bound minus upper bound times D*A*B*C*E/N.
            F = ((4*h*h*A-k*h*B)*D*C*E
                 + M*A*B*E - s*(K*D+N)*A*B*C)
            neg = [(mon,int(coef)) for mon,coef in F.items() if coef<0]
            print(("clique" if clique else "independent",shared,region),
                  "terms",len(F),"negative",len(neg),
                  "examples",sorted(neg,key=lambda x:(sum(x[0]),x[0]))[:4],
                  "constant", F.get((0,0,0,0),0),flush=True)

# Alternative certificate for independent hubs when t >= k/2.
# Bound lambda1 by p+e, where e(p+e)=t(s+4c);
# bound 1+lambda2 by k+d, where d(p+d)=ts.
# m-(p+e)(k+d)=e^2+d^2-ed-e=(d-e/2)^2+e*(3*e/4-1).
# Check t(s+4c)>= (4/3)(p+4/3) at t=k/2, by expansion.
for shared in (False,True):
    s=u+(1 if shared else 3)
    c=v+1 if shared else P.zero
    k=s+c+w
    F=9*k*(s+4*c)-24*k-8
    print("independent high-t spectral certificate", shared,
          "coefficients:", sorted((mon,int(coef)) for mon,coef in F.items()))
```
