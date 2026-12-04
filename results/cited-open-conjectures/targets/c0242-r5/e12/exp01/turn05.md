```python
from math import comb
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
from subprocess import run, TimeoutExpired
from sympy import prevprime

n, D = 8217, 8214
gaps = [(225,232),(401,402),(429,436),(825,826),(935,942),(1115,1116),
        (1271,1278),(1457,1458),(1697,1704),(1797,1798),(2021,2022),
        (2237,2242),(2439,2446),(2595,2604),(2661,2664),(2837,2844),
        (2957,2958),(3071,3076),(3357,3364),(3435,3436),(3671,3672),(3891,3898)]
free = set(range(225,4001)) - set(range(1369,1373)) - set(range(2731,2758))

# For a first prime, transform (c0,c1,c2,c3) to
# (c0-c3,c1-c2,c1+c2,c0+c3). Negative reflection preserves the
# first two coordinates and negates the last two. Bucket on the first
# invariant, so even a 32-pair join never stores 2^32 records.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
using I=uint32_t;
using Row=array<int,4>;
constexpr U one=0x0001000100010001ULL, guard=one<<14;
U P;
int p;
int mod(int x){int y=x%p;return y<0?y+p:y;}
U pack(Row a){U v=0;for(int j=0;j<4;j++)v|=U(mod(a[j]))<<(16*j);return v;}
U add(U x,U y){U z=x+y,f=(z+(guard-P))&guard;return z-((f-(f>>14))&P);}
U hashkey(U x){x^=x>>23;x*=0x9e3779b97f4a7c15ULL;return x^(x>>32);}
vector<U> sums(const vector<U>& c){
    vector<U> v(size_t(1)<<c.size());
    size_t h=1;
    for(U x:c){for(size_t k=0;k<h;k++)v[k+h]=add(v[k],x);h*=2;}
    return v;
}
Row readrow(){Row a;for(auto& x:a)cin>>x;return a;}
struct Rec{U key;I mask;int next;};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    char mode;cin>>mode>>p;P=one*p;
    if(mode=='W'){
        int m;cin>>m;int h=m/2;
        vector<U> ca,cb;
        for(int i=0;i<m;i++){
            Row a=readrow();
            U c=pack({a[1]-a[2],a[1]+a[2],a[0]+a[3],a[0]-a[3]});
            (i<h?ca:cb).push_back(c);
        }
        auto A=sums(ca),B=sums(cb);
        vector<vector<pair<U,I>>> groups(p);
        constexpr U lo=(1ULL<<48)-1;
        for(I i=0;i<B.size();i++)groups[B[i]>>48].push_back({B[i]&lo,i});
        size_t avg=((1ULL<<m)+p-1)/p,cap=1;
        while(cap<2*avg+16)cap*=2;
        vector<int> head(cap);
        vector<Rec> records;records.reserve(avg+1024);
        for(int s=0;s<p;s++){
            fill(head.begin(),head.end(),-1);records.clear();
            for(I i=0;i<A.size();i++){
                int t=s-int(A[i]>>48);if(t<0)t+=p;
                U low=A[i]&lo;
                for(auto [b,j]:groups[t]){
                    U k=add(low,b);
                    U wanted=(k&65535)|(add(P-k,0)&0x0000ffffffff0000ULL);
                    I mask=i|(j<<h);
                    if(k==wanted)cout<<mask<<' '<<mask<<'\n';
                    for(int e=head[hashkey(wanted)&(cap-1)];e>=0;e=records[e].next)
                        if(records[e].key==wanted)cout<<records[e].mask<<' '<<mask<<'\n';
                    int &bucket=head[hashkey(k)&(cap-1)];
                    records.push_back({k,mask,bucket});bucket=int(records.size()-1);
                }
            }
        }
    }else{
        int u,v,s;cin>>u>>v>>s;
        vector<U> a(u),b(v);
        for(auto& c:a)c=pack(readrow());
        for(auto& c:b){Row r=readrow();for(auto& x:r)x=-x;c=pack(r);}
        auto A=sums(a),B=sums(b);
        size_t mask=2*A.size()-1;
        vector<int> head(mask+1,-1),next(A.size());
        for(I i=0;i<A.size();i++){auto h=hashkey(A[i])&mask;next[i]=head[h];head[h]=i;}
        for(int l=0;l<s;l++){
            Row r=readrow();for(auto& x:r)x=-x;U off=pack(r);
            for(I j=0;j<B.size();j++){
                U k=add(off,B[j]);
                for(int e=head[hashkey(k)&mask];e>=0;e=next[e])
                    if(A[e]==k)cout<<l<<' '<<e<<' '<<j<<'\n';
            }
        }
    }
}
'''

def rows(p):
    d,r = D-p,n-p
    b = [0]*(r+7)
    b[3] = 1
    for i in range(1,d+1):
        b[3+i] = -b[2+i]*(d+1-i)*pow(i,-1,p) % p
    return [tuple(b[3+k-t] for t in range(4)) for k in range(r+1)]

def positions(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def residue(C,I,L,R,p):
    z=[0]*4
    for x,rev in ((L,False),(R,True)):
        for i in positions(x):
            c=C[I[i]]
            for j in range(4):
                z[j]+=c[3-j if rev else j]
    return tuple(v%p for v in z)

def request(exe, header, data, timeout):
    text=header+'\n'+'\n'.join(' '.join(map(str,row)) for row in data)
    out=run([exe],input=text,text=True,capture_output=True,check=True,timeout=timeout)
    return [tuple(map(int,line.split())) for line in out.stdout.splitlines()]

def prime0(a):
    return int(prevprime(n-a+1))

tic=monotonic()
deadline=tic+265
todo=sorted(gaps,key=lambda ab:(n-prime0(ab[0])-ab[0]+1,ab[0]))
remaining=[]
solved=0
with TemporaryDirectory() as tmp:
    path=Path(tmp)/'join.cpp';path.write_text(src)
    exe=str(Path(tmp)/'join')
    run(['g++','-std=c++17','-O3',str(path),'-o',exe],check=True)
    for a,b in todo:
        if monotonic()>deadline-2:
            remaining.append((a,b,'not started'))
            continue
        p=prime0(a)
        I=sorted(free.intersection(range(a,n-p+1)))
        E=(1<<sum(k<=b for k in I))-1
        assert I[0]==a and I[-1]==n-p and len(I)<=32
        history=[]
        try:
            C=rows(p)
            hits=request(exe,f'W {p} {len(I)}',[C[k] for k in I],deadline-monotonic())
            assert (0,0) in hits
            states={(max(L,R),min(L,R)) for L,R in hits if (L|R)&E}
            history.append((p,len(I),len(hits),len(states)))
            # Check every reported full match in the original four rows.
            assert all(residue(C,I,L,R,p)==(0,)*4 for L,R in hits)
            while states:
                if n-p>=4000:
                    for L,R in states:
                        support=sorted([I[i] for i in positions(L)]+[n-I[i] for i in positions(R)])
                        w=[(-1)**k*comb(n,k) for k in support]
                        M=tuple(sum(z*k**j for z,k in zip(w,support)) for j in range(4))
                        if M==(0,)*4:
                            print("EXACT COUNTEREXAMPLE",n,support,M,flush=True)
                            raise SystemExit
                    states=set()
                    break
                q=int(prevprime(p))
                new=sorted(free.intersection(range(n-p+1,n-q+1)))
                C=rows(q);m=len(new);s=len(states)
                u=min(22,2*m,m+(s.bit_length()-1)//2)
                v=2*m-u
                if v>23 or s*(1<<v)>135_000_000 or monotonic()>deadline-1:
                    remaining.append((a,b,('extension',q,m,s)))
                    break
                parents=sorted(states)
                cols=[C[k] for k in new]+[C[k][::-1] for k in new]
                base=[residue(C,I,L,R,q) for L,R in parents]
                hits=request(exe,f'E {q} {u} {v} {s}',cols+base,deadline-monotonic())
                states=set()
                for z,lo,hi in hits:
                    word=lo|(hi<<u)
                    L,R=parents[z]
                    L|=(word&((1<<m)-1))<<len(I)
                    R|=(word>>m)<<len(I)
                    states.add((max(L,R),min(L,R)))
                I+=new;p=q
                assert all(residue(C,I,L,R,q)==(0,)*4 for L,R in states)
                history.append((q,m,s,len(states)))
            if not states:
                solved+=b-a+1
            print((a,b),history,'elapsed',round(monotonic()-tic,1),flush=True)
        except TimeoutExpired:
            remaining.append((a,b,('timeout',history)))
print('first-deviation indices closed this run:',solved,'of',sum(b-a+1 for a,b in gaps))
print('remaining intervals:',remaining)
```
