```python
from collections import Counter
from itertools import product
from math import comb
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic
import numpy as np
from sympy import prevprime

n, D = 8217, 8214
a, b = 2595, 2604
free = set(range(225, 4001)) - set(range(1369, 1373)) - set(range(2731, 2758))
p = int(prevprime(n-a+1))
I = sorted(free.intersection(range(a, n-p+1)))
assert p == 5591 and I == list(range(2595, 2627))

src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
using M=uint32_t;
constexpr U one=0x0001000100010001ULL, guard=one<<14, low48=(1ULL<<48)-1;
U P;
int p;
int mod(int x){int t=x%p;return t<0?t+p:t;}
U add(U x,U y){U z=x+y,f=(z+(guard-P))&guard;return z-((f-(f>>14))&P);}
U hashkey(U x){x^=x>>23;x*=0x9e3779b97f4a7c15ULL;return x^(x>>32);}
struct Entry{U key; M mask; int next;};
struct Part{U low; M mask;};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int m;cin>>p>>m;P=one*p;
    assert(m<=32 && (p&1));
    int h=m/2;
    vector<U> A(1ULL<<h),B(1ULL<<(m-h));
    for(int i=0;i<m;i++){
        int x,y,z,w;cin>>x>>y>>z>>w;
        U col=U(mod(y-z))|(U(mod(y+z))<<16)|(U(mod(x+w))<<32)|(U(mod(x-w))<<48);
        auto &v=(i<h?A:B); M len=M(1)<<(i<h?i:i-h);
        for(M j=0;j<len;j++)v[len+j]=add(v[j],col);
    }
    vector<vector<Part>> groups(p);
    for(M j=0;j<B.size();j++)groups[B[j]>>48].push_back({B[j]&low48,j<<h});
    size_t avg=((1ULL<<m)+p-1)/p,cap=1;
    while(cap<2*avg+16)cap*=2;
    vector<int> head(cap);
    vector<Entry> rec;rec.reserve(avg+1024);
    U visited=0, matches=0;
    for(int s=0;s<p;s++){
        fill(head.begin(),head.end(),-1);rec.clear();
        for(M i=0;i<A.size();i++){
            int t=s-int(A[i]>>48);if(t<0)t+=p;
            U low=A[i]&low48;
            for(const auto &part:groups[t]){
                U k=add(low,part.low);
                // Minus reflection fixes both difference lanes and negates both sum lanes.
                U wanted=(k&65535)|(add(P-k,0)&0x0000ffffffff0000ULL);
                M mask=i|part.mask;
                if(k==wanted){cout<<mask<<' '<<mask<<'\n';++matches;}
                for(int e=head[hashkey(wanted)&(cap-1)];e>=0;e=rec[e].next)
                    if(rec[e].key==wanted){cout<<rec[e].mask<<' '<<mask<<'\n';++matches;}
                int &slot=head[hashkey(k)&(cap-1)];
                rec.push_back({k,mask,slot});slot=int(rec.size()-1);
            }
        }
        visited+=rec.size();
    }
    assert(visited==(1ULL<<m));
    cerr<<visited<<' '<<matches<<'\n';
}
'''

def rows(q):
    d, r = D-q, n-q
    c = [0]*(r+7)
    c[3] = 1
    for i in range(1, d+1):
        c[3+i] = -c[2+i]*(d+1-i)*pow(i, -1, q) % q
    C = [tuple(c[3+k-t] for t in range(4)) for k in range(r+1)]
    for k in (0, a, r-2, r):
        for t in range(4):
            h = k-t
            assert C[k][t] == ((-1)**h*comb(D,h) % q if h >= 0 else 0)
    return C

def wide(exe, q, cols):
    text = f'{q} {len(cols)}\n'+'\n'.join(' '.join(map(str,c)) for c in cols)
    result = run([exe], input=text, capture_output=True, text=True, check=True, timeout=274)
    answers = [tuple(map(int, line.split())) for line in result.stdout.splitlines()]
    visited, matches = map(int, result.stderr.split())
    assert visited == 1 << len(cols) and matches == len(answers)
    pairs = {(max(x,y),min(x,y)) for x,y in answers}
    assert len(pairs) == matches
    return pairs, visited

def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask -= bit

def residue(C, I, L, R, q):
    v = [0]*4
    for x, rev in ((L,False),(R,True)):
        for i in positions(x):
            c = C[I[i]]
            for j in range(4):
                v[j] += c[3-j if rev else j]
    return tuple(x%q for x in v)

tic = monotonic()
with TemporaryDirectory() as temp:
    path = Path(temp)/'wide.cpp'
    path.write_text(src)
    exe = str(Path(temp)/'wide')
    run(['g++','-std=c++17','-O3',str(path),'-o',exe],check=True)
    test = [(i%7,(i*i+2)%7,(3*i+1)%7,(i**3+1)%7) for i in range(8)]
    exact = [tuple(sum(test[i][j] for i in positions(mask))%7 for j in range(4))
             for mask in range(256)]
    expected = {(L,R) for L in range(256) for R in range(L+1)
                if all((x+y)%7==0 for x,y in zip(exact[L],exact[R][::-1]))}
    assert wide(exe,7,test)[0] == expected
    C = rows(p)
    print("starting final wide strip", p, I[0], I[-1], flush=True)
    hits, visited = wide(exe,p,[C[k] for k in I])

assert (0,0) in hits and all(residue(C,I,L,R,p)==(0,)*4 for L,R in hits)
E = (1 << (b-a+1))-1
states = sorted((L,R) for L,R in hits if (L|R)&E)
def hist(states, I):
    return dict(sorted(Counter(I[((x|y)&-(x|y)).bit_length()-1] for x,y in states).items()))
print("prime",p,"half masks visited",visited,"unordered matches incl zero",len(hits),
      "diagonal",sum(x==y for x,y in hits),"eligible",len(states),
      "by first index",hist(states,I),"elapsed",round(monotonic()-tic,1),flush=True)

def subset(cols, q):
    ans = np.empty((1<<len(cols),4),dtype=np.int32)
    ans[0] = 0
    for i,c in enumerate(cols):
        h = 1<<i
        ans[h:2*h] = ans[:h]+c
    return ans%q

while states and n-p < 4000:
    q = int(prevprime(p))
    new = sorted(free.intersection(range(n-p+1,n-q+1)))
    C = rows(q)
    m = len(new)
    cols = [C[k] for k in new]+[C[k][::-1] for k in new]
    radix = np.array([1,q,q*q,q**3],dtype=np.int64)
    parents = np.array([residue(C,I,L,R,q) for L,R in states],dtype=np.int32)
    # Index the parents; enumerate all 2^(2m) ordered tail assignments in chunks.
    pk = ((-parents)%q) @ radix
    perm = np.argsort(pk,kind='stable')
    pk = pk[perm]
    h = min(16,len(cols))
    low, high = subset(cols[:h],q), subset(cols[h:],q)
    children = set()
    for i,base in enumerate(high):
        query = ((low+base)%q) @ radix
        start = pk.searchsorted(query)
        hit = np.flatnonzero(pk[np.minimum(start,len(pk)-1)] == query)
        end = pk.searchsorted(query[hit],side='right')
        for z,e in zip(hit,end):
            tail = (i<<h)|int(z)
            for u in perm[start[z]:e]:
                L,R = states[int(u)]
                L |= (tail & ((1<<m)-1))<<len(I)
                R |= (tail>>m)<<len(I)
                children.add((max(L,R),min(L,R)))
    I += new
    assert all(residue(C,I,L,R,q)==(0,)*4 for L,R in children)
    print("prime",q,"new pairs",m,"ordered tails",1<<(2*m),"parents",len(states),
          "children",len(children),"by first index",hist(children,I),flush=True)
    states,p = sorted(children),q

witnesses = []
for L,R in states:
    S = sorted([I[i] for i in positions(L)]+[n-I[i] for i in positions(R)])
    weights = [(-1)**k*comb(n,k) for k in S]
    moments = tuple(sum(w*k**j for k,w in zip(S,weights)) for j in range(4))
    if moments == (0,)*4:
        witnesses.append((n,S,moments))
print("complete nonconstant supports checked:",len(states),"exact counterexamples:",witnesses)
```
