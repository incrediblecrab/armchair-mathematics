```python
from itertools import combinations, permutations, product
from math import comb, factorial, lcm
from collections import Counter
import time

E,H,R=2047,47,7
def pts(m): return [i for i in range(11) if m>>i&1]
def sub(m,k): return [sum(1<<i for i in u) for u in combinations(pts(m),k)]
old=sorted({((h<<i)|(h>>(11-i)))&E for h in (47,115,155,213,233,331) for i in range(11)})
split=sub(H,4)
K=sorted(set(old)-{H}|set(split))
through=sorted(h for h in old if h!=H and h&R==R)
ordinary=sorted(set(old)-{H}-set(through))
T=sub(E,3)
pairs=sub(E,2)
assert len(ordinary)==62

# Independent simplicial-generator computation on the boundary row.
# For h_S=alpha-sum_{F>=S} x_F the Chow degree of a degree-four
# product, and the LLPP Euler value of the corresponding product of
# 1-L_{h_S}^{-1}, use the strict rank (dragon Hall-Rado) test.
flats=[0]+sub(E,1)+pairs+T+K+[E]
rk={m:(5 if m==E else 4 if m in K else m.bit_count()) for m in flats}
def rank(m):return min(v for g,v in rk.items() if g&m==m)
gen=[R]+[h for h in split if h&R==R]
def ok(exp):
    for m in range(1,8):
        u=n=0
        for j in range(3):
            if m>>j&1: u|=gen[j];n+=exp[j]
        if n>=rank(u):return False
    return True
V=sum(factorial(4)//(factorial(i)*factorial(j)*factorial(k))*3**i
      for i,j,k in product(range(5),repeat=3) if i+j+k==4 and ok((i,j,k)))
Q=sum((-1)**(i+j+k)*comb(3,i) for i,j,k in product(range(4),range(2),range(2)) if ok((i,j,k)))
print("a=5 simplicial generators / coefficients / absolute (V,Q)",gen,[3,1,1],(V,Q),flush=True)

# Close the a-2 maximum branch at every a. B is an unchanged pentad
# through R. Outside B there are no heavy triples. Every ordinary pentad
# of height >=4 meets B in a triple U. Above each such U the excesses
# b_h-t_U away from B sum to <=2. Enumerate all 4^9 internal heights,
# with exact local capacities and exact maximal loss in each meet group.
def gap2(a):
    B=through[0]; us=sub(B,3); ui=us.index(R)
    ps=[[i for i,u in enumerate(us) if u&p==p] for p in sub(B,2)]
    costs=[]
    for t in range(4):
        costs.append(max(sum(comb(t+v,4) for v in e)+(1-sum(e) if t==3 else 0)
                         for e in product(range(3),repeat=3) if sum(e)<=2))
    # Exactly three other unchanged pentads over each U != R.
    assert all(sum(h&u==u for h in ordinary)==3 for u in us if u!=R)
    base=comb(a-1,4)+4-a+(a-5)-comb(a-2,4)
    best=count=0
    for ext in product(range(4),repeat=9):
        z=list(ext);z.insert(ui,3)
        if any(z[i]+z[j]+z[k]>a-2 for i,j,k in ps): continue
        count+=1;best=max(best,sum(costs[t] for t in ext))
    return base,costs,count,base-best
for a in range(7,13):
    print("a / a-2 branch: fixed Q, losses at t=0..3, feasible local tuples, Q lower bound",a,gap2(a),flush=True)

# Three successive interval witnesses (empty, point, pair) define
# nonnegative mass on ordered triples, total a^3. The mass on triples
# entirely inside a pentad h is >=b_h^3. Use this to charge variable
# pentad costs; at a triple u the star obeys sum b <= a+(k-1)t_u.
# Also bound arbitrary heavy-triple losses by sharing a+8-sum(b_h)
# among its four incident pentads. The positive share is possible only
# at b=3,4, where at most one heavy triple fits inside h. Fixed pentads
# through R with b<=4 cannot contain an additional heavy triple.
parts=list(map(pts,(R,H^R,E^H)))
grp=[]
for perm in product(*(permutations(v) for v in parts)):
    pi=dict(zip(sum(parts,[]),sum(map(list,perm),[])))
    def im(m):return sum(1<<pi[j] for j in pts(m))
    if all(im(h) in old for h in old):grp.append({h:im(h) for h in old})
inc=[[h for h in K if h&u==u] for u in T]
ts_by_pair=[[i for i,u in enumerate(T) if u&p==p] for p in pairs]
ps_by_pt=[[i for i,p in enumerate(pairs) if p>>j&1] for j in range(11)]
U=lcm(*(j**3 for j in range(1,9))) # score units are 1/(4U)
def charge(P,children,values,z,a):
    # Layer-cake bound: highest price achievable inside each mandatory
    # set, with its required mass. This is a rational LP dual bound.
    top=max(values)
    if not top:return 0
    deadlines={}
    for g,b in z.items():
        if b and g&P==P:
            v=max((w for m,w in zip(children,values) if m&g==m),default=top)
            if v<top:deadlines[v]=max(deadlines.get(v,0),b)
    loss=last=mass=0
    for v,b in sorted(deadlines.items()):
        loss+=(v-last)*mass;last=v;mass=max(b,mass)
    return a*top-loss-(top-last)*mass

def bound(a,d,heavy,M,B=0):
    z={h:4 if h&R==R else 0 for h in split}
    z.update({h:3+n for h,n in zip(through,d)})
    if B:z[B]=M
    z[R]=3
    def tc(u):
        if u==R:return 3
        if u&H==u:return 0
        return min([3 if heavy else 2]+[a-b for h,b in z.items() if h&u!=u])
    caps={u:tc(u) for u in T}
    mx={h:min([M]+[a-b+caps.get(g&h,0) for g,b in z.items() if g&h!=g]) for h in ordinary if h!=B}
    base=comb(a-1,4)+4-a+sum(d)-sum(comb(v+3,4) for v in d)
    def cost(v):return 4*comb(v,4)+(max(0,a+8-4*v) if heavy and v>=3 else 0)
    if B:base4=4*base-cost(M)
    else:base4=4*base
    best=-10**9
    for shift in sorted({0,4,cost(3),cost(4),cost(5)}):
        price=[max(0,cost(v)-shift)*(U//v**3) if v>=3 else 0 for v in range(M+1)]
        upfront=sum(min(shift,max(cost(v) for v in range(m+1))) for m in mx.values())
        const=base4-upfront
        raw=base4-sum(max(cost(v) for v in range(m+1)) for m in mx.values())
        best=max(best,-((-raw)//4))
        if best>=0:break
        cp=[];memo={}
        for u,hs in zip(T,inc):
            free=tuple(sorted(mx[h] for h in hs if h in mx))
            fixed=tuple(z[h] for h in hs if h not in mx)
            t=min([caps[u]]+list(free)+list(fixed))
            # Evaluating with star bound at its maximum t is safe *only*
            # if all heights can rise to t. Some may stay lower, so take
            # a maximum over each actual t, with its own lower bounds.
            key=(free,len(hs),sum(fixed),t)
            if key not in memo:
                peak=0
                for n in range(t+1):
                    budget=a+(len(hs)-1)*n-sum(fixed)
                    dp={0:0}
                    for m in free:
                        nd={}
                        for k,q in dp.items():
                            for b in range(n,min(m,budget-k)+1):
                                nd[k+b]=max(nd.get(k+b,0),q+price[b])
                        dp=nd
                    if dp and budget>=0:peak=max(peak,max(dp.values()))
                memo[key]=peak
            cp.append(memo[key])
        pair=[charge(p,[T[j] for j in js],[cp[j] for j in js],z,a) for p,js in zip(pairs,ts_by_pair)]
        point=[charge(1<<j,[pairs[i] for i in ids],[pair[i] for i in ids],z,a) for j,ids in enumerate(ps_by_pt)]
        var=charge(0,[1<<j for j in range(11)],point,z,a)
        best=max(best,-((var-const*U)//(4*U)))
        if best>=0:break
    return best

start=time.monotonic()
for heavy in [False,True]:
    for a in [10,11,12]:
        ds=[d for d in product(range(a-4),repeat=3) if list(d)==sorted(d) and sum(d)<=a-5]
        full=[];partial=[];refined=Counter()
        for d in ds:
            if time.monotonic()-start>245:break
            if max(d)==a-5:
                full.append(d);continue
            lb=bound(a,d,heavy,a-4)
            if lb>=0:full.append(d);continue
            # Condition on the attained maximum ordinary height. Intersect
            # its stabilizer with the already fixed through-R height data.
            gr=[p for p in grp if all(d[through.index(p[h])]==v for h,v in zip(through,d))]
            reps=[h for h in ordinary if h==min(p[h] for p in gr)]
            passed=-1;bad=[]
            for m in range(3,a-3):
                if bound(a,d,heavy,m)>=0:
                    passed=m;continue
                if time.monotonic()-start>245:break
                fail=[h for h in reps if bound(a,d,heavy,m,h)<0]
                refined[m]+=len(reps)-len(fail)
                if fail:bad.append((m,len(fail),len(reps)))
                if not bad:passed=m
            if not bad and passed==a-4:full.append(d)
            else:partial.append((d,passed,bad))
        print("outside heavy allowed / a / complete d exclusions / total / partially bounded d "
              "(d,largest uniformly excluded ordinary cap, unresolved max-anchor orbits):",
              heavy,a,len(full),len(ds),partial,"anchor refinements",dict(refined),flush=True)
        if time.monotonic()-start>245:break
    if time.monotonic()-start>245:break
```
