```python
from itertools import product

# Test the stronger trace inequality on the finite range k<20.
# Only normalized gateway means are retained; all discarded modes have A+I eigenvalue 1.
def one(k,h,p,a,c):
    def w(t):  # sign of q*T_ii at q=t/8, used only outside [k,h]
        K,H=8*k-t,8*h-t
        return t*(8-t)*K*H+64*p*(a*(K-8*a)*H+c*(H-8*c)*K)
    Y=next((t for t in range(4*(k+h+3),8*h,-1) if w(t)>=0),8*h)
    P=next((t for t in range(min(14,8*k-1),0,-1) if w(t)>=0),0)
    N=next((t for t in range(14,0,-1) if w(-t)>=0),0)
    return Y,P,N  # lower bounds, scaled by 8, for y, positive tail, negative tail

def good(k,h,Y,P,N):
    return 16*Y+P*P+N*N>=64*(k+h+3)

def count(j,s,k,h,p,r,e,a,c,b,d,o):
    K,H=j-k*s,j-h*s
    L=abs(K*H)
    B=s*s*L
    U,V=s**3*(L//K),s**3*(L//H)
    z=j*(s-j)*L
    X=z+p*((a+c)*B+a*a*U+c*c*V)
    Z=z+r*((b+d)*B+b*b*U+d*d*V)
    W=e*j*s*L+o*B+a*b*U+c*d*V
    det=X*Z-p*r*W**2
    return (K<0)+(H<0)+(1 if det<0 else (1+(det>0))*(X+Z>0))

def top_upper(rank,args,scale):
    k,h,p,r,*_=args
    l,u=k*scale-1,(k+h+p+r)*scale
    while u-l>1:
        z=(u+l)//2
        if count(2*z+1,2*scale,*args)>=rank:
            l=z
        else:
            u=z
    return 2*u+1

for k in range(1,20):
    nbase=ngr=nspec=0
    for h in (k,k+1):
        pool={}
        for p in range(1,10):
            pool[p]=[]
            for a,c in product(range(1,k+1),range(1,h+1)):
                t=one(k,h,p,a,c)
                if not good(k,h,*t):
                    pool[p].append((a,c,*t))
        for p in range(1,10):
            for r in range(p,10):
                nbase+=(k*h)**2
                for (a,c,y1,s1,t1),(b,d,y2,s2,t2) in product(pool[p],pool[r]):
                    if good(k,h,max(y1,y2),max(s1,s2),max(t1,t2)):
                        continue
                    ngr+=1
                    for e in (0,1):
                        m=k*(k-1)//2+h*(h-1)//2+p*(a+c)+r*(b+d)+e*p*r
                        for o in range(max(0,a+b-k)+max(0,c+d-h),min(a,b)+min(c,d)+1):
                            args=(k,h,p,r,e,a,c,b,d,o)
                            for scale in (1<<12,1<<30):
                                y=top_upper(1,args,scale)
                                x=top_upper(2,args,scale)
                                if (y-2*scale)**2+x*x<=2*m*(2*scale)**2:
                                    break
                            else:
                                print("TRACE NOT CERTIFIED",args,"2m",2*m,
                                      "upper numerators y,x",y,x,"denominator",2*scale,flush=True)
                                raise SystemExit
                            nspec+=1
    print(k,"attachment tuples",nbase,"requiring two types",ngr,
          "exact two-type spectral certificates",nspec,flush=True)
```
