```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic

# Core labels are in cyclic order starting at u=0. Outsiders X=8,Y=9
# are inserted in that order. Bit 256*m+n represents their two core masks.
P=list(combinations(range(10),2))
def edge(i,j): return (i,j) if i<j else (j,i)
ALL=(1<<65536)-1
bits=[int.from_bytes(bytes(sum(((8*j+k)>>i&1)<<k for k in range(8))
                           for j in range(8192)), 'little') for i in range(16)]
alt=(0,9,1,8,2,7,3,6,4,5)
paths=(alt,tuple(9-i for i in alt))
def matchings(t):
    if not t:
        yield ()
    else:
        for i in range(1,len(t)):
            for rem in matchings(t[1:i]+t[i+1:]):
                yield ((t[0],t[i]),)+rem
def families():
    for perm in permutations((5,6,7)):
        yield 'two-arc',4,tuple(zip((1,2,3),perm))
    for M in matchings(tuple(range(1,7))):
        yield 'one-arc',7,M

def table(v,M,g,h):
    order=[]
    for i in range(8):
        order.append(i)
        if i==g:order.append(8)
        if i==h:order.append(9)
    blue={edge(0,v),*M}
    for x,y in M:
        blue.update((edge(0,x),edge(0,y),edge(v,x),edge(v,y)))
    optional=[edge(x,y) for x,_ in M for _,y in M
              if x<y and edge(x,y) not in blue]
    assert len(optional)==len(set(optional))
    index={p:1<<i for i,p in enumerate(optional)}
    outside={(i,8):bits[8+i] for i in range(8)}
    outside.update({(i,9):bits[i] for i in range(8)})
    # Three K4 gap tests per single outsider, without requiring the matching
    # to be induced. Test both gap ends in their actual cyclic order.
    gap_ok=ALL
    for z in (8,9):
        for x,y in M:
            K={0,v,x,y}
            k=order.index(z)
            left=next(order[(k-i)%10] for i in range(1,10) if order[(k-i)%10] in K)
            right=next(order[(k+i)%10] for i in range(1,10) if order[(k+i)%10] in K)
            gap_ok &= ~(outside[left,z]&outside[right,z])
    bad=[{},{}]
    kmax=1<<len(optional)
    for Q in combinations(order,5):
        cycle=[edge(Q[i-1],Q[i]) for i in range(5)]
        t=0; masks=ALL; need=0
        for p in cycle:
            if p in blue:continue
            if p in index:t|=index[p]
            elif p in outside:masks &= outside[p]
            elif p==(8,9):need=1
            else:break
        else:
            for color in range(need,2):
                bad[color][t]=bad[color].get(t,0)|masks
    blue_ok=[]
    for color in (0,1):
        a=[bad[color].get(i,0) for i in range(kmax)]
        for bit in index.values():
            for i in range(kmax):
                if i&bit:a[i]|=a[i^bit]
        blue_ok.append([ALL^j for j in a])
        assert not (blue_ok[-1][0]&~gap_ok)
    stats=Counter()
    for cut in range(10):
        T=order[cut:]+order[:cut]
        allowed=[]
        for color in (0,1):
            rules=[]
            for pat in paths:
                t=0; safe=0
                for i,j in zip(pat,pat[1:]):
                    p=edge(T[i],T[j])
                    if p in blue or (p==(8,9) and color):
                        safe=ALL;break
                    if p in index:t|=index[p]
                    if p in outside:safe|=outside[p]
                if safe!=ALL:rules.append((t,safe))
            acc=0
            for k,ok in enumerate(blue_ok[color]):
                if not ok:continue
                for t,safe in rules:
                    if not k&t:ok &= safe
                acc|=ok
                if acc==blue_ok[color][0]:break
            allowed.append(acc)
        red,blu=allowed
        stats['tables']+=1
        stats['pass_single_gap']+=gap_ok.bit_count()
        stats['neither']+=(gap_ok&~(red|blu)).bit_count()
        stats['red_only']+=(red&~blu).bit_count()
        stats['blue_only']+=(blu&~red).bit_count()
        stats['either']+=(red&blu).bit_count()
        stats['extra_rejected_by_red_paths']+=((blue_ok[0][0]|blue_ok[1][0])&~(red|blu)).bit_count()
    return stats

start=monotonic()
for typ in ('two-arc','one-arc'):
    totals=Counter()
    for name,v,M in families():
        if name!=typ:continue
        for g in range(8):
            for h in range(g,8):totals.update(table(v,M,g,h))
    assert totals['pass_single_gap']==sum(totals[k] for k in ('neither','red_only','blue_only','either'))
    print(typ,dict(totals),"elapsed",round(monotonic()-start,1),flush=True)
print("Local type/cut counts only; no K40 placement is excluded by a table count alone.")
```
