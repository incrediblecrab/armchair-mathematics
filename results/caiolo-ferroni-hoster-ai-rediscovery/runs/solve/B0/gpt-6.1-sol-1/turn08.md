```python
import math, time, random, itertools
import numpy as np
import sympy as sp

start = time.time()
random.seed(441909)
x = sp.Symbol("x")

def plus(a,b,c=1):
    if len(a)<len(b): a.extend([0]*(len(b)-len(a)))
    for i,v in enumerate(b): a[i]+=c*v
    return a

def interval(p,d):
    out=[0]*(len(p)+d-1)
    running=0
    for i in range(len(out)):
        if i<len(p): running+=p[i]
        if i>=d and i-d<len(p): running-=p[i-d]
        out[i]=running
    return out

def gamma(h):
    assert h==h[::-1]
    rem=h[:]; d=len(h)-1; g=[]
    for i in range(d//2+1):
        a=rem[i]; g.append(a)
        for j in range(d-2*i+1): rem[i+j]-=a*math.comb(d-2*i,j)
    assert not any(rem)
    return g

exact_checks=0
best=(float("inf"),None)
def check(h,label):
    global exact_checks,best
    g=gamma(h)
    assert min(g)>=0,(label,h,g)
    if len(g)<3 or not g[-1]: return None
    d=len(g)-1
    for j in range(1,d):
        ratio=g[j]**2*(j+1)*(d-j+1)/(g[j-1]*g[j+1]*j*(d-j))
        if ratio<best[0]: best=ratio,(label,j,g)
    scale=(math.log(g[0])-math.log(g[-1]))/d
    logs=[math.log(c)+i*scale if c else -math.inf for i,c in enumerate(g)]
    m=max(logs)
    roots=np.polynomial.polynomial.polyroots([math.exp(v-m) for v in logs])
    if not any(abs(z.imag)>1e-4*max(1,abs(z.real)) for z in roots):
        return None
    p=sp.Poly.from_list(g[::-1],x).sqf_part()
    exact_checks+=1
    nr=p.count_roots(-sp.oo,0)
    if nr<p.degree():
        result=label,h,g,(p.degree(),nr)
        print("EXACT FAILURE:",result,flush=True)
        return result

def component(spec):
    kind,r,param=spec
    table=[]
    for b in range(r+1):
        if kind=="U":
            table.append([math.comb(param if b==r else b,a) if a<b else 1
                          for a in range(b+1)])
        else:
            q=param; row=[1]
            for a in range(1,b+1):
                row.append(row[-1]*(q**(b-a+1)-1)//(q**a-1))
            table.append(row)
    return table

def evaluate(specs):
    tables=[component(s) for s in specs]
    states=sorted(itertools.product(*(range(s[1]+1) for s in specs)),key=sum)
    rank=sum(s[1] for s in specs)
    F={}
    aggregate=[[0]*(k+1) for k in range(rank+1)]
    for state in states:
        k=sum(state)
        if not k:
            f=[1]
        else:
            sums=[[0]*(j+1) for j in range(k)]
            for lower in itertools.product(*(range(a+1) for a in state)):
                if lower==state: continue
                j=sum(lower)
                coefficient=math.prod(tables[i][state[i]][lower[i]]
                                      for i in range(len(state)))
                plus(sums[j],F[lower],coefficient)
            f=[0]*(k+1)
            for j,p in enumerate(sums):
                plus(f,interval(p,k-j+1),-(-1)**(k-j))
            assert f==f[::-1] and min(f)>0
        F[state]=f
        multiplicity=math.prod(tables[i][-1][state[i]] for i in range(len(state)))
        plus(aggregate[k],f,multiplicity)
    checked=0
    for t in range(5,rank+1):
        h=[0]*t
        for j in range(t):
            plus(h,interval(aggregate[j],t-j),-(-1)**(t-j))
        checked+=1
        found=check(h,("truncation",t,"of direct sum",specs))
        if found: return found,checked
    return None,checked

trials=0; polynomial_count=0; found=None
print("Starting compressed direct-sum search",flush=True)
while time.time()-start<210 and found is None:
    number=random.choices([2,3,4],[7,3,1])[0]
    maxr={2:12,3:7,4:4}[number]
    specs=[]
    for i in range(number):
        r=random.randint(1,maxr)
        if random.random()<.30:
            specs.append(("PG",r,random.choice([2,3,4,7,31])))
        else:
            n=random.choice([r,r+1,2*r,10*r,100*r,10**6+r])
            specs.append(("U",r,n))
    found,count=evaluate(specs)
    trials+=1; polynomial_count+=count
    if trials%100==0:
        print("progress",trials,polynomial_count,round(time.time()-start,1),flush=True)
print("Direct sums:",trials,"polynomials including truncations:",polynomial_count,
      "exact root-count checks triggered:",exact_checks,
      "elapsed:",round(time.time()-start,2))
print("Smallest normalized Newton ratio (failure would be <1):",best)
print("FOUND:",found)
```
