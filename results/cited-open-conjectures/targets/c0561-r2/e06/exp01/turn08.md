```python
from itertools import product, permutations
from math import comb, lcm
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

# Work on the unrestricted subcases in which some PAIR Q is unshattered.
# First certify two reductions exactly. Neither requires symmetry of B.
W7 = [F(1), F(6,7), F(2,3), F(2,5)]
W8 = [F(1), F(7,8), F(5,7), F(1,2), F(1,5)]
V9 = [F(1), F(8,9), F(3,4), F(4,7), F(1,6)]
# V9 is the worst case, charging EVERY shattered four-set 1/6.
# W8 follows from the reported W7 bound by a one-tag split and averaging.
for k in range(5):
    q = (8-k)* (W7[k] if k<4 else 0) + k*(W7[k-1] if k else 0)
    assert q/8 == W8[k]

# If deletion of any one coordinate leaves an antichain, it preserves
# size. Shattering counts on the eight remaining coordinates cannot grow.
# Charge the negative rank-four difference to rank three by 4h4 <= 5h3.
gaps = [v-w for v,w in zip(V9,W8)]
assert all(g>=0 for g in gaps[:4]) and gaps[4]<0
assert gaps[3]+F(5,4)*gaps[4]>=0
print("deletable-coordinate certificate: coefficient gaps, residual rank-three gap",
      list(map(str,gaps)), str(gaps[3]+F(5,4)*gaps[4]), flush=True)

# If Q has only two opposite trace patterns, its two seven-point fibers
# are antichains. A core probe shattered by exactly one contributes V9[k];
# if shattered by both it also has TWO distinct one-tag extensions.
# This works for antiparallel tags 01,10 as well as duplicate tags 00,11.
single = [V9[k]-W7[k] for k in range(4)]
double = [V9[k]+2*V9[k+1]-2*W7[k] for k in range(4)]
assert min(single+double)>=0
print("opposite-pattern certificate: single and double support slack",
      list(map(str,single)),list(map(str,double)),flush=True)
# Two adjacent patterns have a constant coordinate, already covered.
# Thus every unshattered pair of a failure has EXACTLY THREE patterns.
# Also every coordinate x requires a directed witness A\B={x}.

# For a three-pattern pair, price the exact local Boolean possibilities.
# Index the other seven coordinates by rank k. For a k-probe Y, record:
# which unions of tag fibers shatter Y, the tags selecting Y as a member,
# and the tags selecting its seven-point complement. No assumptions about
# symmetry within the seven coordinates or about uniformity of fibers.
w = [252,224,189,144,84]
def le(x,y): return x&y==x
def shflags(k):
    if k==0: return [254]  # each of the three fibers is nonempty
    if k>4: return [0]     # no shattering datum used at these ranks
    ans = []
    for f in range(0,256,2):
        if any((f>>i&1) and not(f>>j&1) for i in range(1,8)
               for j in range(1,8) if le(i,j)): continue
        # Maximal nonshattering unions each need a different missing trace.
        maximal = [i for i in range(8) if not(f>>i&1) and
                   all((f>>j&1) for j in range(8) if i!=j and le(i,j))]
        if len(maximal)<=1<<k: ans.append(f)
    return ans
def on(f,u): return (f>>u)&1
def run(missing):
    tags = tuple(x for x in range(4) if x!=missing)
    ti = {x:1<<j for j,x in enumerate(tags)}
    def has(bits,tag): return int(bool(bits & ti.get(tag,0)))
    anti = [u for u in range(8) if not any(u>>i&1 and u>>j&1 and le(a,b)
             for i,a in enumerate(tags) for j,b in enumerate(tags) if i!=j)]
    pairs = [(i,j) for i in range(3) for j in range(i+1,3)
             if le(tags[i],tags[j]) or le(tags[j],tags[i])]
    halves = [[sum(ti[t] for t in tags if bool(t&b)==v) for v in (False,True)]
              for b in (1,2)]
    # Maximal chains in [0,7] x 2^Q. For a random permutation of the
    # seven core coordinates, a rank-k membership occupies a given chain
    # position with probability 1/C(7,k).
    chains = []
    for u in range(9):
        for v in range(9):
            if u==v: continue
            k=t=0
            c = {(k,t)}
            for i in range(9):
                if i==u: t |= 1
                elif i==v: t |= 2
                else: k += 1
                c.add((k,t))
            chains.append(c)

    names = {}
    rhs = []
    eq = []
    def row(key,b=0,e=False):
        if key not in names:
            names[key]=len(rhs); rhs.append(b); eq.append(e)
        return names[key]
    norm = [row(('N',k),comb(7,k),True) for k in range(8)]
    rr,cc,dd,cost,group = [],[],[],[],[]
    ex = [row(('exception',u),0) for u in (0,1,2)]
    sizeup = row(('maxsize',),114)
    sizelo = row(('minsize',),-21)
    # All nine coordinates vary, else the deletable-coordinate proof applies.
    active = row(('all7singletons',),-7)
    for k in range(8):
        for f,mem,cmem in product(shflags(k),anti,anti):
            if k in (0,7):
                low,high = (mem,cmem) if k==0 else (cmem,mem)
                # Empty/full core member forbids every member in a
                # strictly higher/lower nonempty tag fiber, respectively.
                if any(has(low,t) and any(t!=s and le(t,s) for s in tags)
                       for t in tags): continue
                if any(has(high,t) and any(t!=s and le(s,t) for s in tags)
                       for t in tags): continue
                if low&high: continue
            j = len(cost)
            entries = {}
            def put(r,a):
                if a: entries[r]=entries.get(r,0)+a
            put(norm[k],1)
            # Match full joint membership marginals under complementation.
            if k<4:
                put(row(('comp',k,mem,cmem),0,True),1)
            else:
                put(row(('comp',7-k,cmem,mem),0,True),-1)
            n = mem.bit_count()
            put(sizeup,n); put(sizelo,-n)
            for t in tags:
                bit = ti[t]
                selected = has(mem,t)
                # Reported seven-point credit bound multiplied by 105.
                s = on(f,bit)
                put(row(('seven',t)),105*selected -
                    ((105,90,70,42)[k]*s if k<=3 else 0) +
                    21*int(k==3 and s and not((mem|cmem)&bit)))
            for a,b in pairs:
                p,q = 1<<a,1<<b
                # Comparable tag patterns collapse to a genuine eight-point
                # antichain, whose core/extended shattering flags are exact.
                v = 280*((mem&p!=0)+(mem&q!=0))
                if k<=4:
                    v -= int(280*W8[k])*on(f,p|q)
                if k<4:
                    v -= int(280*W8[k+1])*(on(f,p)&on(f,q))
                put(row(('eight',a,b)),v)
            for z,c in enumerate(chains):
                put(row(('chain',z),105),sum(has(mem,t) for t in tags if (k,t) in c)
                    * (105//comb(7,k)))
            if k<=4:
                for u in range(1,8):
                    # Normalized shattering densities decrease with rank.
                    if k:
                        put(row(('down',k-1,u)),comb(7,k-1)*on(f,u))
                    if k<4:
                        put(row(('down',k,u)),-comb(7,k+1)*on(f,u))
            if k==1: put(active,-on(f,7))
            val = -252*n
            if k<=4:
                s = on(f,7)
                val += w[k]*s
                if k==4 and s and not(has(mem,0) or has(cmem,3)):
                    val -= 42
                    put(ex[0],-1)
            if k<=3:
                for x,(a,b) in enumerate(halves,1):
                    s = on(f,a)&on(f,b)
                    val += w[k+1]*s
                    if k==3 and s and not(has(mem,x) or has(cmem,3^x)):
                        val -= 42
                        put(ex[x],-1)
            rr.extend(entries); cc.extend([j]*len(entries)); dd.extend(entries.values())
            cost.append(val); group.append(k)
    A = coo_matrix((dd,(rr,cc)),shape=(len(rhs),len(cost))).tocsr()
    A.sum_duplicates()
    eq = np.array(eq,dtype=bool); rhs=np.array(rhs,dtype=np.int64)
    cost=np.asarray(cost,dtype=np.int64); group=np.asarray(group)
    print("three-pattern missing tag",missing,"integer relaxation dimensions",A.shape,flush=True)
    for x in (0,1,2):
        rhs[ex[x]]=-1
        res=linprog(cost,A_ub=A[~eq],b_ub=rhs[~eq],A_eq=A[eq],b_eq=rhs[eq],
                    bounds=(0,None),method="highs",options={"time_limit":25})
        if res.success:
            # Even for a nonoptimal rounded dual, restore feasibility by
            # taking the worst reduced cost within each exact rank mass.
            den=100000
            price=np.zeros(len(rhs),dtype=np.int64)
            price[~eq]=np.minimum(0,np.rint(den*res.ineqlin.marginals)).astype(np.int64)
            price[eq]=np.rint(den*res.eqlin.marginals).astype(np.int64)
            rc=den*cost-A.T@price
            bound=F(int(rhs@price)+sum(comb(7,k)*int(rc[group==k].min())
                                       for k in range(8)),den)
            print("exception tag",x,"certified lower bound on 252D-42t",bound,
                  "CLOSED" if bound>=0 else "OPEN (not a family)",flush=True)
        else:
            print("exception tag",x,"OPEN:",res.message,flush=True)
        rhs[ex[x]]=0
for missing in (0,1): # up to complementation and interchange of the two tags
    run(missing)
```
