```python
# Refine the loss vector: after shifting in a minimal pair {i,j}, the
# new singleton {j} has endpoint y^{j}=x^{i,j}. Both i and j are sensitive
# there. Since i is outside all successor blocks, at most s-2 subsequent
# shifts can lose this singleton, rather than the usual s-1.
def marked_pairs(s, K):
    E = {}
    for N in range(2*K+1):
        for a in range(min(s,N)+1):
            if (N-a)%2:
                continue
            d=(N-a)//2
            if a+d>K:
                continue
            for mark in range(min(1,a)+1):
                key=(a,d,mark)
                if d==0:
                    E[key]=True
                    continue
                U=(s-1)*(a-mark)
                V=(s-2)*mark
                # p ordinary singleton losses, z marked singleton losses,
                # q pair losses. Only a minimum q for each (p,z) matters.
                opts=[]
                for p in range(a-mark+1):
                    for z in range(mark+1):
                        for q in range(d):
                            h=d-1-q
                            if any(E.get((a+1-p-z+t,h-t,1),False)
                                   for t in range(h+1)):
                                opts.append((p,z,q))
                                break
                inf=10000
                dp=[[0]*(V+1) for _ in range(U+1)]
                for _ in range(2*d):
                    dp=[[min((q+dp[u-p][v-z] for p,z,q in opts
                              if p<=u and z<=v),default=inf)
                         for v in range(V+1)] for u in range(U+1)]
                E[key]=dp[U][V] <= (s-2)*d
    return E

for s in (2,3,4,5):
    E=marked_pairs(s,32)
    rows=[]
    for mark in (0,1):
        row=[]
        for a in range(mark,s+1):
            ds=[d for d in range(33-a) if E[a,d,mark]]
            assert ds==list(range(1+max(ds)))
            row.append(max(ds))
        rows.append(row)
    print("s",s,"unmarked caps",rows[0],"marked caps (a starts at 1)",rows[1])
    if s==5:
        print("implied 26-block support lower bound",
              min(78-2*a-d for a,d in enumerate(rows[0])))
```
