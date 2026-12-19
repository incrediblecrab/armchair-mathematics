```python
from sympy.polys.rings import ring
from sympy import ZZ

P,u,v,w,z = ring("u,v,w,z", ZZ)

# Seek one certificate for both hub variants: m >= lambda1*(k+d)
# where d*(k-gamma+d)=t*s. Test positive multipliers, which preserve
# the sign and can remove the few negative coefficients from turn 4.
for clique in (0,1):
    for shared in (False,True):
        s = u+(1 if shared else 3)
        c = v+1 if shared else P.zero
        k = s+c+w
        p,h,q = k-1,s+2*c,s+4*c
        K = k-(1-clique)
        D,N = K+1,1+z
        T,X = K*D+s*N,k*D+s*N
        Q = N*T
        C = D**2 if clique else P.one
        J = 2*Q-C if clique else P.zero
        L = k*p*D**2*C+Q*(2*h*C+J)
        Y = D*C*X
        B = T*(2*h*C+J)-p*s*D*C
        E = (L+Y)*(L-J*D*X)-Q*q*(C*X)**2
        F = B*E-T*h**2*(C*X)**2*Y
        assert L-p*Y == N*B and min(B.values()) > 0
        assert B.get((0,0,0,0),0) > 0
        if min(F.values()) > 0:
            print("direct",clique,shared,"B,F terms",len(B),len(F),
                  "constant F",F.get((0,0,0,0),0),flush=True)
            continue
        found = False
        for multiplier in (w+z,1+w+z,w+2*z,1+w+2*z,1+u+v+w+z):
            G = F
            for exponent in range(1,17):
                G = G*multiplier
                if min(G.values()) > 0:
                    print("certified",clique,shared,"multiplier",str(multiplier),
                          "power",exponent,"terms",len(G),
                          "F constant",F.get((0,0,0,0),0),flush=True)
                    found = True
                    break
            if found:
                break
        if not found:
            # Split the orthant into w>=z and z>=w. Substitute the smaller
            # variable plus a nonnegative difference for the larger.
            for idx,sub in ((2,w+z),(3,w+z)):
                G = P.zero
                powers = [sub**i for i in range(1+max(m[idx] for m in F))]
                for (a,b,i,j),coeff in F.items():
                    term = u**a*v**b
                    G += coeff*term*(powers[i]*z**j if idx==2 else w**i*powers[j])
                print("order cone",clique,shared,idx,"terms",len(G),
                      "negative",sum(e<0 for e in G.values()),flush=True)
```
