```python
import numpy as np
from math import comb
# Projective point sets defined by Schubert cells: keep a point iff its
# last nonzero coordinate is in D.  A k-space with pivot sequence I is
# spanned by retained points iff its last pivot belongs to D.
def scan(q,R):
    T=np.longdouble
    # B[w,j,i] sums [x^i]F(flat) over all spanned j-subspaces of w.
    B=np.ones((1,1,1),dtype=T)
    best=(1,);cnt=0
    for r in range(1,R+1):
        ids=np.arange(1<<r)
        C=np.zeros((1<<r,r+1,r+1),dtype=T)
        for t in range(r):
            small=(ids&((1<<t)-1))|((ids>>(t+1))<<t)
            C[:,:r,:r]+=T(q)**(r-1-t)*B[small]
        for j in range(r):
            C[:,j,:]/=(T(q)**(r-j)-1)/(q-1)
        F=np.zeros((1<<r,r+1),dtype=T);H=F[:,:-1].copy()
        for j in range(r):
            sg=(-1)**(r-j+1);p=C[:,j,:j+1]*sg
            for b in range(r-j):
                H[:,b:b+j+1]+=p
            F[:,r-j:]+=p
        F[:,:r]+=H
        C[1<<(r-1):,r,:]=F[1<<(r-1):]
        if r>=5:
            G=[]
            for i in range((r-1)//2+1):
                g=H[1<<(r-1):,i].copy()
                for j,u in enumerate(G):g-=comb(r-1-2*j,i-j)*u
                G.append(g)
            for w,g in enumerate(np.array(G).T):
                cnt+=1
                if min(g)<=0:
                    print("numerical precision",r,w);continue
                l=np.log(g); l+=np.arange(len(g))*(l[0]-l[-1])/(len(g)-1)
                z=sorted(np.roots(np.array(np.exp(l-max(l)),float)[::-1]),key=abs)
                s=min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
                if max(abs(a.imag)/abs(a) for a in z)>1e-6:
                    print("CANDIDATE",q,r,w+2**(r-1),flush=True);return
                if s<best[0]:best=(s,r,w+(1<<(r-1)))
        B=C
    print(q,cnt,"smallest relative separation",best,flush=True)
for q in (2,3,7,31,257):scan(q,12)
```
