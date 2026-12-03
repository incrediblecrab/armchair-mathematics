```python
from math import comb
from collections import Counter

def test_prime(p):
    q, n = p*p, p*p-1
    ds = [d for d in range(2,n+1) if n%d == 0][::-1]
    needed = {n,p-1} | {n//d for d in ds}
    # Q[j][k] = Delta^k (m^j) at m=1.
    Q, v = {}, [1]
    for j in range(1,n+1):
        v = [(k+1)*(v[k] if k<len(v) else 0) +
             (k*v[k-1] if k else 0) for k in range(j+1)]
        if j in needed:
            Q[j] = v
    def D(j,k):
        return Q[j][k] if k<=j else 0

    # For k=0 insert the G-set of binary functions on F_q modulo
    # complementation, with z acting trivially. Every affine element has an
    # odd cycle, so it fixes exactly 2^(number of cycles - 1) classes.
    failures = []
    cert0 = None
    peak = 0
    for k in range(n+1):
        base = int(k==0)
        E = comb(2*n,n)*D(n,k) - base*2**n
        B = p*comb(2*p-2,p-1)*D(p-1,k) - base*2**(p-1)
        rem = {}
        for d in ds:
            b = n//d
            rem[d,0] = comb(2*b,b)*D(b,k) - base*2**b
            rem[d,1] = (4**b*D(b,k) if d%2==0 else base*2**b) - base*2**b

        # Lift graphs L <= F_q^* x <z> either to L itself, or to T semidirect L.
        # Both coset actions give the same marks on nontranslation multipliers.
        caps = {}
        for h in ds:
            for a in range(1+(h%2==0)):
                size = 2*n//h
                count,r = divmod(rem[h,a],size)
                assert r==0 and count>=0, (p,k,h,a,rem[h,a])
                if not count:
                    continue
                caps[h,a] = count
                for d in ds:
                    if h%d==0:
                        rem[d,a*((h//d)%2)] -= size*count
        assert not any(rem.values()) and E%2==0 and B%2==0

        # Choose lifts with full translation subgroup. Their contribution at
        # a nonzero translation is 2*n/h per orbit. h=1 supplies multiples of 2*n.
        target = (B//2)%n
        prev = {0:None}
        for label,count in caps.items():
            w = n//label[0]
            cnt = min(count,target//w)
            chunk = 1
            while cnt:
                take = min(cnt,chunk)
                inc = w*take
                for old in tuple(prev):
                    new = old+inc
                    if new<=target and new not in prev:
                        prev[new] = (old,label,take)
                cnt -= take
                chunk *= 2
            if target in prev:
                break
        if target not in prev:
            failures.append((k,'residue',target,len(prev)))
            continue
        take = Counter()
        s = target
        while s:
            s,label,c = prev[s]
            take[label] += c
        assert all(take[L]<=c for L,c in caps.items())
        used = sum(2*n//h*c for (h,a),c in take.items())
        Bfree, r = divmod(B-used,2*n)
        assert r==0 and Bfree>=0
        other = sum(2*n//h*(c-take[h,a]) for (h,a),c in caps.items())
        reg,r = divmod(E-B-q*other,2*n*q)
        if r or reg<0:
            failures.append((k,'regular remainder',r,reg))
            continue
        cert = [(0,h,a,c-take[h,a]) for (h,a),c in caps.items() if c>take[h,a]]
        cert += [(2,h,a,c) for (h,a),c in take.items()]
        cert += [(r,1,0,c) for r,c in ((0,reg),(2,Bfree)) if c]
        peak = max(peak,len(cert))

        # Verify the full character, including signed translations, with integers.
        for d in [1,0]+ds:
            for s in (0,1):
                f,e,b = (0,p,p) if d==0 else ((0,1,q) if d==1 else (1,d,n//d))
                j = f+b-1
                want = ((base*2**j if e%2 else 4**b*D(b,k)) if s else
                        e**(1-f)*comb(2*j,j)*D(j,k))
                got = base*2**j
                for r,h,a,c in cert:
                    i = d or 1
                    if h%i or s!=a*((h//i)%2):
                        continue
                    w = 2*n//h
                    got += c*w*((q if r==0 else 1) if d==1 else
                                int(r==2) if d==0 else 1)
                assert got==want,(p,k,d,s,got,want)
        if k==0:
            cert0=cert
    print("p",p,"certified differences",n+1-len(failures),"/",n+1,
          "max orbit types",peak,"failures",failures[:12],flush=True)
    if p in (3,5):
        print("m=1: binary quotient plus (translation rank,h,twist,multiplicity)",cert0,
              flush=True)

for p in (3,5,7,11,13,17,19):
    test_prime(p)
```
