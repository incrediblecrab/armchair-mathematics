```python
from math import comb
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
from sympy import primerange

n, m = 8241, 8238
# Last singleton before the 1,224-way branch in turn 3.
e, c = 453, 3907
copies = {1373*j+s for j in range(7) for s in range(4)}
known = set(range(e)) | set(range(n-e+1,n+1)) | set(range(c,n-c+1)) | copies
states = [0]
outer = list(reversed(list(map(int, primerange(5950, 7789)))))
center = list(reversed(list(map(int, primerange(3000, 3907)))))
lastzero = (e,c)
start = monotonic()

# Hash the full four-residue key, retaining every collision and duplicate.
# Generate one slab of the highest residue at a time from two quarter sums.
src = r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
using I=uint32_t;
const U lane=0x0001000100010001ULL;
I p;
U bias;
inline U add(U x,U y){
    U w=x+y;
    return w-((((w+bias)&(lane<<15))>>15)*p);
}
struct Item { U x; I mask; };
vector<U> sums(const vector<U>& a,int begin,int end){
    vector<U> v(1U<<(end-begin));
    for(int j=begin;j<end;++j){
        I b=1U<<(j-begin);
        for(I i=0;i<b;++i) v[b+i]=add(v[i],a[j]);
    }
    return v;
}
struct Quarter {
    int g;
    vector<U> high;
    vector<I> bounds;
    vector<Item> low;
    Quarter(const vector<U>& a):g(a.size()/2),
        high(sums(a,g,a.size())),bounds(2*p+1){
        auto v=sums(a,0,g);
        for(U x:v) ++bounds[(x>>48)+1];
        for(I j=0;j<p;++j) bounds[j+1]+=bounds[j];
        auto cursor=bounds;
        low.resize(2*v.size());
        for(I i=0;i<v.size();++i) low[cursor[v[i]>>48]++]={v[i],i};
        for(I j=0;j<v.size();++j) low[j+v.size()]=low[j];
        for(I j=0;j<=p;++j) bounds[p+j]=v.size()+bounds[j];
    }
    template<class F> void visit(I L,I R,U base,F f) const {
        for(I i=0;i<high.size();++i){
            U x=add(high[i],base);
            I k=L+p-I(x>>48);
            if(k>=p) k-=p;
            for(I j=bounds[k],end=bounds[k+R-L];j<end;++j)
                f(add(x,low[j].x),(i<<g)|low[j].mask);
        }
    }
};
struct Entry { U key; I mask; int next; };
int main(){
    ios::sync_with_stdio(false); cin.tie(nullptr);
    int l,r,ng;
    if(!(cin>>p>>l>>r>>ng)) return 1;
    bias=lane*(32768-p);
    vector<U> a(l),b(r),base(ng);
    for(auto& x:a) cin>>x;
    for(auto& x:b) cin>>x;
    for(auto& x:base) cin>>x;
    Quarter A(a),B(b);
    U na=1ULL<<l;
    I width=max<U>(1,min<U>(p,(U(p)<<16)/na));
    U expected=(na*width+p-1)/p;
    I size=4;
    while(size<2*expected) size*=2;
    vector<int> heads(size,-1);
    vector<Entry> items;
    items.reserve(expected+1024);
    auto hash=[&](U x)->I{
        x^=x>>29; x*=0x9e3779b97f4a7c15ULL; x^=x>>32;
        return I(x)&(size-1);
    };
    for(I L=0;L<p;L+=width){
        I R=min(p,L+width);
        fill(heads.begin(),heads.end(),-1); items.clear();
        A.visit(L,R,0,[&](U key,I mask){
            I z=hash(key);
            items.push_back({key,mask,heads[z]}); heads[z]=items.size()-1;
        });
        if(items.empty()) continue;
        for(int t=0;t<ng;++t) B.visit(L,R,base[t],[&](U key,I mask){
            for(int j=heads[hash(key)];j>=0;j=items[j].next)
                if(items[j].key==key)
                    cout<<t<<' '<<items[j].mask<<' '<<mask<<'\n';
        });
    }
}
'''

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b

def pack(v,p):
    return sum((x%p) << (16*s) for s,x in enumerate(v))

def extend(p,q,exe):
    global states,e,c,lastzero
    r = m-q*p
    assert 0 <= r < p-3
    cs = [1]
    z = 1
    for i in range(1,r+1):
        z = z*(r+1-i)//i
        cs.append(((-1 if i&1 else 1)*z)%p)
    a = {j*p+i:tuple((-1)**j*comb(q,j)*cs[i-s]%p if 0<=i-s<=r else 0
                     for s in range(4))
         for j in range(q+1) for i in range(r+4)}
    free = sorted(a.keys()-known)
    left,right = free[:len(free)//2],free[len(free)//2:]
    def residual(x):
        v = [0]*4
        for k in bits(x):
            if k in a:
                for s in range(4):
                    v[s] -= a[k][s]
        return pack(v,p)
    groups = {}
    for x in states:
        groups.setdefault(residual(x),[]).append(x)
    bases = list(groups)
    work = (1<<len(left)) + len(groups)*(1<<len(right))
    if max(len(left),len(right))>31 or work>3_000_000_000:
        print("join budget: p,q,half widths,distinct bases,half-word visits",
              p,q,len(left),len(right),len(groups),work,flush=True)
        return False
    A = [pack(a[k],p) for k in left]
    B = [pack([-v for v in a[k]],p) for k in right]
    data = ' '.join(map(str,[p,len(A),len(B),len(groups)]+A+B+bases))
    remaining = 255-(monotonic()-start)
    if remaining < 4:
        return False
    try:
        out = subprocess.run([exe],input=data,text=True,capture_output=True,
                             check=True,timeout=remaining).stdout
    except subprocess.TimeoutExpired:
        print("time budget at p,q",p,q,flush=True)
        return False
    ans = []
    for line in out.splitlines():
        t,l,h = map(int,line.split())
        v = sum(1 << left[j] for j in bits(l)) | sum(1 << right[j] for j in bits(h))
        ans.extend(x|v for x in groups[bases[t]])
    assert 0 in ans and len(ans)==len(set(ans))
    assert all(residual(x)==0 for x in ans)
    states = ans
    known.update(a)
    e = max(e,n-q*p+1)
    if q==2: c = min(c,p)
    if states==[0]: lastzero=(e,c)
    print("q,p",q,p,"free",len(free),"e,c",e,c,"count",len(states),
          "seconds",round(monotonic()-start,1),flush=True)
    return True

with TemporaryDirectory() as td:
    path = Path(td)/"join.cpp"
    path.write_text(src)
    exe = str(Path(td)/"join")
    subprocess.run(["c++","-O3","-std=c++17",str(path),"-o",exe],check=True)
    # Check wrapping, repeated keys, multiple targets, and all mask identities
    # against an independent coordinatewise enumeration before large joins.
    tp=11
    aa=[(8,3,7,10),(5,9,4,2),(0,0,0,0)]
    bb=[(10,4,1,8),(3,8,7,2),(0,0,0,0)]
    bases=[(0,0,0,0),(9,10,6,2),aa[0]]
    def vec(cols,mask):
        return tuple(sum(cols[j][s] for j in bits(mask))%tp for s in range(4))
    expect={(t,i,j) for t,v in enumerate(bases) for i in range(8) for j in range(8)
            if vec(aa,i)==tuple((x+y)%tp for x,y in zip(v,vec(bb,j)))}
    inp=' '.join(map(str,[tp,3,3,3]+[pack(v,tp) for v in aa+bb+bases]))
    got=subprocess.check_output([exe],input=inp,text=True).splitlines()
    assert len(got)==len(expect) and {tuple(map(int,z.split())) for z in got}==expect

    while outer and center:
        T=c-1
        Q,U=Fraction(T,n-T+1),n-2*T
        bound=Q/(1-Q**2)+Fraction(2,U)*Q*(1+Q**2)/(1-Q**2)**2
        if states==[0] and bound<1:
            print("DOMINANCE: T,U,q,tail",T,U,Q,bound,flush=True)
            break
        if e>=c:
            weights=[1]
            for k in range(n):
                weights.append(-weights[-1]*(n-k)//(k+1))
            for x in states:
                if x:
                    print("complete support",list(bits(x)),"moments",
                          [sum(weights[k]*(n-2*k)**j for k in bits(x)) for j in range(4)])
            break
        choices=[]
        for q,ls in ((1,outer),(2,center)):
            p=ls[0]
            r=m-q*p
            free=sum(k not in known for j in range(q+1) for k in range(j*p,j*p+r+4))
            choices.append((free,q,p,ls))
        _,q,p,ls=min(choices,key=lambda a:a[:2])
        if not extend(p,q,exe):
            break
        ls.pop(0)
print("checkpoint e,c",e,c,"survivors",len(states),"last all-zero checkpoint",lastzero,
      "next primes",outer[0],center[0])
if len(states)<=12:
    for x in states: print("ones",list(bits(x)))
```
