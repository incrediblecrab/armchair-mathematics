```python
from collections import Counter
from functools import lru_cache
from math import comb
from random import Random
import sys
sys.set_int_max_str_digits(0)
rng = Random(112031)

@lru_cache(maxsize=100000)
def C(a,b):
    return comb(a,b) if 0 <= b <= a else 0

def experiment(n,s,ell,b,width,blocks,slack):
    # r=1. For a partial chain let W count all selections and let
    # delta = k*(number containing the distinguished label) - h*W.
    # A transition a -> h multiplies W by C(k-a,h), and delta by
    # -C(k-a-1,h-1). Repeated interior blocks can therefore be powered.
    k = s+1
    cut = k-b
    m = n//2
    def side(length,left):
        cap = 1 if left else s
        w = 1 if left else min(b,width)
        start = 1 if left else rng.choice([s,s,b,rng.randint(w,s)])
        levels = [start]+[rng.randint(min(start,b),max(start,b))
                          for _ in range(blocks-2)]+[b]
        if rng.randrange(3):
            levels.sort(reverse=start>b)
        H = ([min(start,b)] if length==1 else
             [levels[i*(blocks-1)//(length-1)] for i in range(length)])
        E = [k-max(a,d)-min(slack,k-max(a,d)) for a,d in zip(H,H[1:])]+[cut]
        sg = [1 if (length-1-i)%2==0 else -1 for i in range(length)]
        A = [h-w if z==1 else h for h,z in zip(H,sg)]
        lo,hi = -k,k
        for i,(a,z) in enumerate(zip(A,sg)):
            top = min(cap if i==0 else k-E[i-1],k-E[i])
            u,v = (-a,top-a) if z==1 else (a-top,a)
            lo,hi = max(lo,u),min(hi,v)
        assert lo<=0<=w<=hi
        edges = Counter()
        for i,(a,z,e) in enumerate(zip(A,sg,E)):
            edges[a,z,e,0] += 1
            if i:
                edges[E[i-1],0,a,z] += 1
        rows = []
        for t in range(lo,hi+1):
            a = A[0]+sg[0]*t
            W = C(cap,a)
            d = W*((k-1)*a if left else -a)
            for (p,f,h,g),power in edges.items():
                prev,nxt=p+f*t,h+g*t
                W *= C(k-prev,nxt)**power
                if d:
                    d *= C(k-prev-1,nxt-1)**power
            # Odd number of transitions from either outer endpoint to cut.
            rows.append((W,-d))
        return A,E,lo,rows

    A,E,lo,L = side(ell,True)
    B,F,low,R = side(m+1-ell,False)
    scale = cut*(k-cut)
    divisor = C(k,cut)*scale
    total = [0]*(len(L)+len(R)-1)
    removed = [0]*len(total)
    for i,(w,d) in enumerate(L):
        for j,(v,f) in enumerate(R):
            allpairs = scale*w*v
            correction = -d*f
            assert 0<=correction<=allpairs
            total[i+j] += allpairs
            removed[i+j] += correction
    coeff = []
    for a,z in zip(total,removed):
        val,rem = divmod(a-z,divisor)
        assert rem==0
        coeff.append(val)
    if n==7 and s==7:
        # Independent direct two-state propagation for each height vector.
        direct = [0]*len(coeff)
        for i in range(len(L)):
            for j in range(len(R)):
                def heights(O,V,t):
                    return [v for a in range(len(O)) for v in
                            (O[a]+(-1)**(len(O)-1-a)*t,V[a])]
                h = heights(A,E,lo+i)+heights(B,F,low+j)[-2::-1]
                absent,present = int(h[0]==0),int(h[0]==1)
                for a,z in zip(h,h[1:]):
                    absent,present = (absent*C(s-a,z)+present*C(s-a+1,z),
                                      absent*C(s-a,z-1))
                direct[i+j] += absent
        assert coeff==direct

    first=next((i for i,v in enumerate(coeff) if v),len(coeff))
    last=next((i for i in reversed(range(len(coeff))) if coeff[i]),-1)
    best = None
    worst_rem = (0,1)
    nt = corrected = 0
    for i in range(first+1,last):
        a,c,d = coeff[i-1:i+2]
        if not c or c*c<a*d:
            h0=[v for p in zip(A,E) for v in p]
            h1=[v for p in zip(B,F) for v in p]
            h=[0]+h0+h1[-2::-1]+[0]
            alpha=[h[j]+h[j+2]-v for j,v in enumerate([1]+[k]*(n-2)+[s])]
            qmin=alpha[2*ell-1]+lo+low
            alpha[2*ell-1]='q'
            print("DEFECT n,r,s,j,alpha,qmin,coeff",n,1,s,2*ell,alpha,qmin,coeff,flush=True)
            raise SystemExit
        nt+=1
        if not removed[i]:
            continue
        corrected+=1
        num,den=c*c,a*d
        if best is None or num*best[1]<den*best[0]:
            best=(num,den)
        if removed[i]*worst_rem[1]>total[i]*worst_rem[0]:
            worst_rem=(removed[i],total[i])
    return nt,corrected,best,worst_rem

for s in (7,31,127,511,1023):
    runs=tests=corrected=0
    best=worst=None
    for n in (7,9,15,33,65,129,257,513,1025):
        m=n//2
        for rep in range(18):
            ell=[1,m,(m+1)//2,max(1,m//4),rng.randint(1,m)][rep%5]
            b=rng.choice([min(3,s),max(2,s//4),max(2,s//2),s-1,s])
            w=rng.choice([1,2,3,5,8])
            blocks=rng.choice([2,3,4,6])
            slack=rng.choice([0,0,0,1,2])
            nt,nc,ratio,frac=experiment(n,s,ell,b,w,blocks,slack)
            runs+=1
            tests+=nt
            corrected+=nc
            if ratio and (best is None or ratio[0]*best[1]<ratio[1]*best[0]):
                best=(*ratio,n,2*ell)
            if worst is None or frac[0]*worst[1]>frac[1]*worst[0]:
                worst=(*frac,n,2*ell)
    def summary(v):
        return None if v is None else (10**6*v[0]//v[1],*v[2:])
    print("r=1, s",s,"complete slices",runs,"interior triples",tests,
          "with nonzero endpoint correction at center",corrected,
          "min corrected C^2/(LR) (floor ppm,n,j)",summary(best),
          "max fraction removed (floor ppm,n,j)",summary(worst),flush=True)
```
