```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter

def orders(k):
    def rec(seq, counts):
        if len(seq) == 2*k:
            yield seq
            return
        for i in range(min(k, len(counts)+1)):
            if i == len(counts):
                yield from rec(seq+(i+1,), counts+(1,))
            elif counts[i] == 1:
                yield from rec(seq+(i+1,), counts[:i]+(2,)+counts[i+1:])
    yield from rec((), ())

@lru_cache(None)
def width(profiles):
    # Dilworth, after identifying masks having identical completion languages.
    p = tuple(sorted(set(profiles)))
    adj = [[j for j,y in enumerate(p) if x != y and x & ~y == 0] for x in p]
    match = {}
    def aug(i, seen):
        for j in adj[i]:
            if j in seen:
                continue
            seen.add(j)
            if j not in match or aug(match[j], seen):
                match[j] = i
                return True
        return False
    ans = len(p) - sum(aug(i,set()) for i in range(len(p)))
    if len(p) <= 8:
        assert ans == max(len(B) for n in range(len(p)+1)
                          for B in combinations(p,n)
                          if all(x&~y and y&~x for x,y in combinations(B,2)))
    return ans

def end_filter(word):
    # Interleave a representative of EVERY uncolored gap, also before the
    # first and after the last occurrence. Repeating a gap does not change
    # its abstract mask calculation. Vertex index 2*i+1 is occurrence i.
    k=max(word); m=len(word); F=(1<<k)-1
    pos=tuple(2*i+1 for i in range(m))
    a,b,y,z=0,1,m-2,m-1
    out=[]
    for headcopy,tailcopy in product((False,True),repeat=2):
        c=[1<<(i-1) for i in word]
        if headcopy: c[b] |= c[a]
        if tailcopy: c[y] |= c[z]
        # Tail normalization: from position y onwards, fix a positional Adam
        # policy that avoids the final z vertex wherever that avoidance is
        # possible. It wins from EVERY originally winning post-visit mask:
        # only z can still add a color. If y can reach z under this policy,
        # give y the ghost color of z. This does not turn a winning prefix
        # into a loss: if the ghost alone completes it at y, Eve could have
        # taken the y..z path instead. Otherwise no suffix visits both y,z.
        #
        # Head normalization is applied AFTER this tail normalization. If the
        # mask col(a)|col(b) wins at b, augment b with col(a); every history
        # reaching b has a subset of that mask. If it loses, a winning
        # unrestricted policy never visits both first positions a and b.
        #
        # A winning controller in the augmented arena lifts to the original:
        # use its edge updates, and keep the fixed avoid-z moves in the tail.
        flags=[]
        for t in range(1<<m):
            if not headcopy and t&3 == 3:
                head=False
            else:
                head=True
            tail=tailcopy or t & (3<<(m-2)) != (3<<(m-2))
            h=0
            for i,ci in enumerate(c):
                if t>>i&1: h |= ci
            flags.append((h,head,tail))
        ws=[]
        for v in range(2*m+1):
            upto=sum(1<<i for i in range(m) if pos[i]<=v)
            at=sum(1<<i for i in range(m) if pos[i]==v)
            H={h for t,(h,head,tail) in enumerate(flags)
               if t&~upto==0 and t&at==at and head and tail}
            T={h for t,(h,head,tail) in enumerate(flags)
               if t&upto==0 and tail}
            # Only the unrestricted policy obeys the head restriction;
            # never apply it to suffixes. T is an overapproximation of ALL
            # suffix masks, regardless of earlier choices or history.
            profiles=tuple(sorted({sum(1<<s for s in T if h|s==F) for h in H}))
            ws.append(width(profiles))
        out.append(tuple(ws))
    return out

# If every vertex has width <=2 under a regime, the two states store maximal
# representatives of the reachable histories of a fixed winning mask policy.
# Use the actual suffix-language preorder, which can only have smaller width
# than the computed preorder. Along an edge a dominated history stays
# dominated: prepend that edge to each testing continuation. At Adam use
# the representative's move; at the destination round its extended history
# up to a representative there. For Eve do this for each enabled edge.
# The extension is itself reachable under the unrestricted policy, so a
# representative always exists. At a sink no representative completes.
def run(k):
    ctr=Counter(); regimes=[Counter() for _ in range(4)]
    histogram=Counter(); hard={}; words=list(orders(k))
    for w in words:
        data=end_filter(w)
        peaks=tuple(max(row) for row in data)
        for i,x in enumerate(peaks): regimes[i][x]+=1
        histogram[peaks]+=1
        ctr[max(peaks)]+=1
        if max(peaks)>2:
            hard[w]={i:tuple(j for j,x in enumerate(row) if x>2)
                     for i,row in enumerate(data) if max(row)>2}
    print('k',k,'color orders',len(words),'worst-case width counts',dict(sorted(ctr.items())),
          'per-regime counts [neither,tail,head,both]',
          [dict(sorted(x.items())) for x in regimes],flush=True)
    print('peak vectors',sorted(histogram.items()),flush=True)
    print('orders still needing CEGIS:',len(hard),
          'first examples (0-based gap/occurrence location):',list(hard.items())[:5],flush=True)
    if k==3:
        print('arbitrarily many interleaved uncolored vertices; orders passing all regimes:',
              len(words)-len(hard),'of',len(words),flush=True)
    else:
        for r in range(5):
            thin=filtered=unresolved=0
            for w in words:
                spans={x:(w.index(x),len(w)-1-w[::-1].index(x)) for x in set(w)}
                old={v for v in range(2*len(w)+1)
                     if sum(2*i+1<v<2*j+1 for i,j in spans.values())>=3}
                new={v for ls in hard.get(w,{}).values() for v in ls}
                # Enumerate multiplicities by positions of uncolored vertices
                # in the mixed word, so the counts match the CEGIS templates.
                for places in combinations(range(len(w)+r),r):
                    occupied={2*i+1 for i in range(len(w))}|{0,2*len(w)}
                    occupied.update(2*(p-j) for j,p in enumerate(places))
                    if not occupied&old: thin+=1
                    elif not occupied&new: filtered+=1
                    else: unresolved+=1
            print('r',r,'width-pruned before',thin,'additional end-filter',filtered,
                  'not ruled out by static filter',unresolved,flush=True)
run(3)
run(4)
```
