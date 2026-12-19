```python
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm
import random
import numpy as np
import networkx as nx

# Perron parametrization: for any positive integer vector x, set
# w_i proportional to x_i/(Ax)_i. Then M=A diag(w) has the *known*
# Perron vector Ax. Conversely, every positive real weight ray has this
# form: take x_i=w_i v_i for a positive Perron vector v of M.
# This lets us compute the actual constrained minimum of U exactly,
# rather than certify only a rational upper approximation to the minimum.
codes=['I@UR|zeyW','IKNJlnYyW','IIe`}nj~?','I?LTMRo~w','I?LT]^u}W','IGL\\mrrzo','I@T|]ni{W','IKLT]Zr~?','IFHL]Zu}O','I@VfVe}vO','IHUuS~k{_','IB]leZRx_','I@R|uvi{W','I@VdUf|~_','I@Y]nfl}_','I@UmfZr~_','I@UmfVt~_','I@Um~Zr~?','I@UmfNx~_','I@UmfF|~_','I@U^F^u}_']
X=(np.arange(1024)[:,None]>>np.arange(10))&1
rng=random.Random(3011662)
tested=residual=interior=onefail=twofail=0
smallest=largest1=largest2=gain=None
for g,code in enumerate(codes):
    G=nx.from_graph6_bytes(code.encode())
    A=nx.to_numpy_array(G,dtype=int)
    E=list(G.edges())
    ind=set(map(int,np.flatnonzero(((X@A)*X).sum(1)==0)))
    col={s|a for s in {b|c for b in ind for c in ind} for a in ind}
    cuts=[1023^s for s in col if not any((s|1<<i) in col for i in range(10) if not s>>i&1)]
    ci=[s for s in ind if 1023^s in col]
    C=[[i for i,(a,b) in enumerate(E) if (s>>a|s>>b)&1] for s in cuts+ci]
    seen=set()
    num=0
    for S in combinations(range(10),6):
        H=G.subgraph(S)
        if sorted(dict(H.degree()).values())!=[3,3,3,3,3,5]:continue
        hub=next(i for i,d in H.degree if d==5)
        cycle=nx.cycle_basis(H.subgraph(set(S)-{hub}))[0]
        for it in range(112):
            x=[1]*10
            if it<32:
                t=it+1
                x[hub]=3*t
                for i in cycle:x[i]=t
            else:
                t=rng.choice((12,24,36,60,120,240))
                x=[rng.randint(1,3) for _ in x]
                x[hub]=rng.randint(2*t,5*t)
                for i in cycle:x[i]=rng.randint(max(1,t//3),2*t)
            ax=list(map(int,A@x))
            ws=[F(a,b) for a,b in zip(x,ax)]
            L=lcm(*(q.denominator for q in ws))
            w=[int(a*L) for a in ws]
            gg=gcd(*w)
            w=tuple(z//gg for z in w)
            assert L%gg==0
            rho=L//gg
            if w in seen or len(set(w))<4 or max(w)<=4*min(w):continue
            seen.add(w);tested+=1
            n=sum(w)
            ew=[w[i]*w[j] for i,j in E]
            e=[sum(ew[j] for j in c) for c in C]
            base=4*n*n-12*sum(ew)
            D=max(base-6*b for b in e[:len(cuts)])
            J=max((4*n*n*(base-6*b)+81*b*b for b in e[len(cuts):]),default=None)
            if D>=0 or (J is not None and J>=0):continue
            residual+=1;num+=1
            M=A*np.array(w,dtype=object)
            assert list(M@np.array(ax,dtype=object))==[rho*a for a in ax]
            P=M@M;Q=P@M
            T=[int(P.trace()),int(Q.trace()),int((P*P.T).sum()),
               int((P*Q.T).sum()),int((Q*Q.T).sum())]
            h,j,k,l=[T[p-2]-rho**p for p in range(3,7)]
            det=j*l-k*k
            assert j>0 and l>0 and det>=0
            a=max(F(0),F(-h,j)); b=F(0)
            U1=(T[0]+a*h)/n**2
            if det>0 and j*k-l*h>0 and k*h-j*j>0:
                a,b=F(j*k-l*h,det),F(k*h-j*j,det)
                interior+=1
            U2=(T[0]+a*h+b*j)/n**2
            assert U2<=U1
            onefail+=int(U1>F(4,9));twofail+=int(U2>F(4,9))
            rec=(g,tuple(x),w,n,rho,D,J,T,a*n,b*n*n,U1,U2)
            if smallest is None or n<smallest[0]: smallest=(n,rec)
            if largest1 is None or U1>largest1[0]: largest1=(U1,rec)
            if largest2 is None or U2>largest2[0]: largest2=(U2,rec)
            if gain is None or U1-U2>gain[0]:gain=(U1-U2,rec)
    print(g,"exact deletion failures",num,flush=True)
print("tested, residual, interior solutions, one-parameter failures, two-parameter failures:",
      tested,residual,interior,onefail,twofail)
print("smallest residual (g,x,w,n,Perron,Dmax,Jmax,T2..6,u,v,minU1,minU2):",smallest[1])
for label,item in (("largest minU1",largest1),("largest minU2",largest2),("largest strict improvement",gain)):
    z,r=item
    q=(z.numerator*10**10)//z.denominator
    print(label,"in [",q,",",q+1,"]/10^10; exact core, x:",codes[r[0]],r[1])
print("full-dimensional census totals D/J, additional U, unresolved:",
      tuple(map(sum,zip(*[(3448736,128,179936),(2554084,9954,1064762),(3531880,80,96840),
        (3476316,1640,150844),(3296880,2868,329052),(2935328,832,692640),(2404506,8762,1215532),
        (2877974,2178,748648),(3052672,5608,570520),(2407602,11626,1209572),(3283604,342,344854),
        (2989004,9578,630218),(3050944,3040,574816),(2674448,8904,945448),(2934559,10382,683859),
        (2451644,18238,1158918),(3057760,6426,564614),(2725184,13832,889784),(2863636,7584,757580),
        (2535124,7550,1086126),(2922852,20436,685512)]))))
```
