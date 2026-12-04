```python
from itertools import product
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Minisat22

start = monotonic()

def test(q, I, J, K):
    r = 1+I+J+K
    m, target, D = r+2, r*q, 4*(q-1)-r
    cutoff = target-4*(q-1)
    def bit(s,h):
        assert 1 <= h < q
        return s*(q-1)+h
    def raw(x,y):
        return [(I+J-1)*x+(J+K-1)*y]+[-x]*I+[-x-y]*J+[-y]*K+[x,y]
    def unfit(d):
        return tuple(bit(2*i+int(v<0),q-abs(v)) for i,v in enumerate(d) if v)
    n = 2*m*(q-1)
    card = CardEnc.atmost(list(range(1,n+1)),D,encoding=EncType.cardnetwrk)
    top = card.nv
    seen = set()
    with Minisat22(bootstrap_with=card.clauses) as sat:
        for s in range(2*m):
            for h in range(2,q):
                sat.add_clause([-bit(s,h),bit(s,h-1)])
        # Only the largest positive deficit in each partition class needs
        # to occur first; sorting positive deficits does not constrain negatives.
        for first,count in [(1,I),(1+I,J),(1+I+J,K)]:
            for i in range(first+1,first+count):
                for h in range(1,q):
                    sat.add_clause([-bit(2*i,h),bit(2*(i-1),h)])
        def add(d):
            c = unfit(d)
            if c not in seen:
                seen.add(c)
                sat.add_clause(c)
        def robust(x,y):
            d = [(v+q//2)%q-q//2 for v in raw(x,y)]
            L = sum(map(abs,d))
            if L%2:
                if L<=cutoff:
                    add(d)
            else:
                for i,v in enumerate(d):
                    if v and L+q-2*abs(v)<=cutoff:
                        d[i] = v-q if v>0 else v+q
                        add(d)
                        d[i] = v
        B=q//2
        xy=sorted(product(range(-B,B+1),repeat=2),
                  key=lambda p:(max(map(abs,p)),sum(map(abs,p))))
        last=0
        for radius in sorted({min(B,t) for t in (1,2,4,8,B)}):
            for x,y in xy:
                if last<max(abs(x),abs(y))<=radius:
                    robust(x,y)
            last=radius
            sat.conf_budget(3000)
            ans=sat.solve_limited()
            if ans is False:
                return "UNSAT robust",radius,len(seen)
            if monotonic()-start>235:
                return "time limit",radius,len(seen)
        # Exact separation oracle for the small ranks. For a fitted lift
        # vector, add a constraint excluding *all* capacities where it
        # can be padded to rq, not merely this capacity assignment.
        if r>7:
            return "open after robust",len(seen)
        for iteration in range(100):
            sat.conf_budget(12000)
            ans=sat.solve_limited()
            if ans is False:
                return "UNSAT exact",iteration,len(seen)
            if ans is None or monotonic()-start>235:
                return "solver limit",iteration,len(seen)
            mod=set(sat.get_model())
            ds=[sum(bit(s,h) in mod for h in range(1,q)) for s in range(2*m)]
            rem=D-sum(ds)
            for s in range(len(ds)):
                z=min(rem,q-1-ds[s])
                ds[s]+=z
                rem-=z
            assert rem==0
            caps=list(zip([q-1-v for v in ds[::2]],[q-1-v for v in ds[1::2]]))
            assert sum(a+b for a,b in caps)==(2*q-1)*r
            def oracle():
                for x in sorted(range(-caps[-2][1],caps[-2][0]+1),key=abs):
                    for y in sorted(range(-caps[-1][1],caps[-1][0]+1),key=abs):
                        lifts=[range((v+b)%q-b,a+1,q)
                               for v,(a,b) in zip(raw(x,y)[:r],caps)]
                        for base in product(*lifts):
                            d=base+(x,y)
                            L=sum(map(abs,d))
                            if L%2 and L<=target<=sum(min(2*a-v,2*b+v)
                                                       for v,(a,b) in zip(d,caps)):
                                return d,L
                return None
            hit=oracle()
            if hit is None:
                return "CANDIDATE",q,(I,J,K),caps
            d,L=hit
            if L<=cutoff:
                add(d)
                continue
            top+=1
            g=top
            sat.add_clause([*unfit(d),g])
            pairflags=[]
            for i,v in enumerate(d):
                p,b=max(v,0),max(-v,0)
                for t in range(1,q-abs(v)):
                    top+=1
                    pairflags.append(top)
                    sat.add_clause([-g,bit(2*i,q-p-t),bit(2*i+1,q-b-t),top])
            bound=(target-L)//2-1
            if bound<0:
                sat.add_clause([-g])
            else:
                enc=CardEnc.atmost(pairflags,bound,top_id=top,encoding=EncType.cardnetwrk)
                top=max(top,enc.nv)
                sat.append_formula(enc.clauses)
        return "iteration limit",len(seen)

for q,r in [(9,5),(27,5),(27,7),(27,11),(81,5),(27,13),(81,7)]:
    results={}
    for i in range(1,r-2):
        for j in range(1,r-1-i):
            k=r-1-i-j
            if i>k:
                continue
            result=test(q,i,j,k)
            results[result[0]]=results.get(result[0],0)+1
            if r<=7 or not result[0].startswith("UNSAT"):
                print(q,r,(i,j,k),result,flush=True)
            if result[0]=="CANDIDATE" or monotonic()-start>235:
                raise SystemExit
    print("summary",q,r,results,"elapsed",round(monotonic()-start,1),flush=True)
```
