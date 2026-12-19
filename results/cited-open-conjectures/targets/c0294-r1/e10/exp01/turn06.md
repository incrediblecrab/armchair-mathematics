```python
from itertools import combinations_with_replacement, product
from collections import defaultdict, Counter
from math import comb
from fractions import Fraction

w = (0,1,4,11,22,35,34)
parts = defaultdict(list)
def generate(p=(), cost=0):
    parts[sum(p)].append((p,cost))
    for j in range(p[-1] if p else 1,7):
        if len(p)<15 and cost+w[j]<40:
            generate(p+(j,),cost+w[j])
generate()
profiles = []
for bucket in parts.values():
    for p,pc in bucket:
        for n,nc in bucket:
            if len(p)+len(n)<=15 and pc+nc<40:
                profiles.append(tuple(-i for i in reversed(n))+(0,)*(15-len(p)-len(n))+p)
assert len(profiles)==len(set(profiles))
new = [x for x in profiles if x[-1]==4 and sum(w[abs(i)]+3*(abs(i)==4) for i in x)>=40]
print("all subthreshold sorted signed profiles",len(profiles),"new up to reversal",len(new))
print("new: max positive mass",max(sum(max(i,0) for i in x) for x in new),
      "max absolute three-score sum",max(max(sum(x[-3:]),-sum(x[:3])) for x in new))

# Hall screen, now over all profiles, not just the six new histograms.
def cross(A,B): return sum(A)*sum(B)-sum(i*j for i,j in zip(A,B))
def internal(A): return comb(sum(A),2)-sum(comb(i,2) for i in A)
hall=set()
for a in (1,2,3):
    A=(a,0,0,0,0)
    for B in product(range(a),repeat=5):
        if sum(B)!=a-1 or B[0]+a>3: continue
        cap=tuple(3-i-j for i,j in zip(A,B))
        for C in product(*(range(i+1) for i in cap)):
            D=tuple(i-j for i,j in zip(cap,C))
            c,d=sum(C),sum(D)
            amin=cross(A,C)-6*a
            hall.add((a,c,d,amin,amin+cross(A,B),
                      internal(C)+cross(C,B)-6*c,6*d-internal(D)-cross(D,B)))
def survives_hall(x):
    low=[sum(x[:i]) for i in range(16)]
    high=[-low[15-i] for i in range(16)]
    for a,c,d,lo,hi,cm,dm in hall:
        if high[a]<lo or low[a]>hi or low[c]>cm or high[d]<dm: continue
        for A in combinations_with_replacement(sorted(set(x)),a):
            if not lo<=sum(A)<=hi: continue
            rem=list(x)
            for u in A:
                if u not in rem: break
                rem.remove(u)
            else:
                if sum(rem[:c])<=cm and (sum(rem[-d:]) if d else 0)>=dm:
                    return True
    return False
print("Hall surviving profiles",sum(map(survives_hall,profiles)),flush=True)

# With at least two cycles the smaller of the two ends has length 3..7.
# Tabulate exact end-score requirements and isolate any older cases
# that would need more than the pair/triple ordering certificates.
for t in range(3,8):
    m=max(sum(i*(3-i) for i in A) for A in product(range(4),repeat=5)
          if sum(A)==t and 2*max(A)<=t)
    req=(t*(15-t)-3*m+1)//2
    old=[x for x in profiles if max(sum(x[-t:]),-sum(x[:t]))>=req]
    print("end",t,"holes <=",m,"|score sum| >=",req,
          "new upper bound",max(max(sum(x[-t:]),-sum(x[:t])) for x in new),
          "all surviving",len(old),"by max |x|",
          sorted(Counter(max(-x[0],x[-1]) for x in old).items()))
p=Fraction(8680,395307*40)
print("certified fraction conditional on cost bound",p,
      "number of selections",p*comb(11,3)**5)
```
