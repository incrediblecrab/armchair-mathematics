```python
from itertools import product, combinations_with_replacement
from collections import Counter

def w(k,h,f,a,c,z):  # z = 8q
    K,H = 8*k-z,8*h-z
    return z*(8-z)*K*H + 64*f*(a*(K-8*a)*H+c*(H-8*c)*K)

def small_modes(k,h,f,a,c):
    def best(ts,sgn,base):
        return next((t for t in ts if w(k,h,f,a,c,base+sgn*t)>=0),0)
    return (best(range(12-4*(h-k),0,-1),1,8*h),
            best(range(min(14,8*k-1),0,-1),1,0),
            best(range(14,0,-1),-1,0))

def passes(s,Y,P,N):
    return 16*Y+P*P+N*N >= 64*(3-s)

def combined(k,h,f,a,c,g,b,d):
    # All gateways with identical coordinates, with each core constant.
    # Dropping the optional gateway cut only lowers this Perron bound.
    for t in range(12-4*(h-k),0,-1):
        z=8*h+t
        K,H=z-8*k,z-8*h
        if 64*((f*a+g*b)**2*h*H+(f*c+g*d)**2*k*K) >= (z-8)*(f+g)*k*h*K*H:
            return t
    return 0

for k in range(1,8):
    for h in (k,k+1):
        bad=[]
        for f,a,c in product(range(1,10),range(1,k+1),range(1,h+1)):
            bounds=small_modes(k,h,f,a,c)
            if not passes(h-k,*bounds):
                bad.append((f,a,c,bounds))
        rem=[]
        tally=Counter()
        for (f,a,c,M),(g,b,d,N) in combinations_with_replacement(bad,2):
            Y,P,L=map(max,zip(M,N))
            if passes(h-k,Y,P,L):
                tally["separate"]+=1
                continue
            Y=max(Y,combined(k,h,f,a,c,g,b,d))
            if passes(h-k,Y,P,L):
                tally["combined"]+=1
                continue
            rem.append((f,a,c,g,b,d,Y,P,L))
        print("cores",k,h,"weak individual types",len(bad),"rescued pairs",dict(tally),"left",rem)

def ends(n,g):
    return ((2,),(4,n),(n,2*n-2),(2*n,))[g]

def positive_ray(values):
    for _ in range(4):
        if values[0]<0:
            return False
        values=[b-a for a,b in zip(values,values[1:])]
    assert values==[0]
    return True

def ray_modes(s,f,i,j):
    def test(t,top):
        for I,J in product(range(len(ends(8,i))),range(len(ends(8+s,j)))):
            val=[]
            slope=[]
            for k in range(8,13):
                h=k+s
                a,c=ends(k,i)[I],ends(h,j)[J]  # 2a,2c
                z=8*h+t if top else t
                K,H=8*k-z,8*h-z
                v=32*(a*(K-4*a)*H+c*(H-4*c)*K)
                val.append(z*(8-z)*K*H+f*v)
                slope.append(v)
            if not positive_ray(val) or (f==2 and not positive_ray(slope)):
                return False
        return True
    def best(upper,sign,top):
        return next((t for t in range(upper,0,-1) if test(sign*t,top)),0)
    return best(12-4*s,1,True),best(14,1,False),best(14,-1,False)

for s in (0,1):
    bounds={z:ray_modes(s,*z) for z in product((1,2),range(4),range(4))}
    good={m for m in bounds.values() if passes(s,*m)}
    front=sorted(m for m in good if not any(n!=m and all(a<=b for a,b in zip(n,m)) for n in good))
    print("k>=8, s",s,"Pareto-minimal sufficient triples",front)
    print("exceptions",[(z,m) for z,m in bounds.items() if not passes(s,*m)])
```
