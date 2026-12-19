```python
from itertools import combinations
from math import factorial, prod
from collections import Counter
import os, shutil, subprocess, tempfile

# Audit the exclusion: only prune after checking twelve concrete indices
# against the alternating rank traversal, independently of the endpoint DP.
def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for rest in compositions(n-i, k-1):
                yield (i,) + rest

cases = []
expected = Counter()
for family, alphabet in [('A',(0,3,5,6,7)), ('B',(1,4,6,7))]:
    for half in range(14):
        c = 27-2*half
        for ns in compositions(half,len(alphabet)):
            a = [0]*8
            for x,k in zip(alphabet,ns):
                a[x] = k
            m = [a[x]+a[(4-x)%8]+c*(x==2) for x in range(8)]
            edges = sum(m[x]*m[y] for x,y in combinations(range(8),2) if y-x in (1,4,7))
            deg = max(sum(m[y] for y in range(8) if abs(x-y) in (1,4,7))
                      for x in range(8) if m[x])
            if edges >= 136 and deg <= 11:
                ways = factorial(half)//prod(factorial(k) for k in ns)
                cases.append(' '.join(map(str,(family,c,ways,*a))))
                expected[family,c] += ways

src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <utility>
using namespace std;
using U=uint32_t;
using I=int64_t;
constexpr U unit=1u<<27, all=unit-1;
int w[27], rem[8];
bool red[8][8];
U H[27][27], vertex[27];

// Read a subset directly in alternating rank order, with no DP or symmetry.
bool traversal(U mask, bool high) {
    int prev=-1;
    while(mask) {
        int i=high ? 31-__builtin_clz(mask) : __builtin_ctz(mask);
        if(prev>=0) {
            int d=abs(w[i]-prev);
            if(d==1 || d==4 || d==7) return false;
        }
        prev=w[i]; mask^=1u<<i; high=!high;
    }
    return true;
}

void direct_check() {
    string u="0505053535666";
    for(int i=0;i<13;++i) {
        w[i]=u[i]-'0';
        w[26-i]=(12-w[i])%8;
    }
    w[13]=2;
    for(int k: {11,12,13}) {
        I cnt[2][3]={}; // low first, high first, both on the same set
        U common=all;
        for(U m=(1u<<k)-1;m<unit;) {
            bool lo=traversal(m,false), hi=traversal(m,true);
            for(int t=0;t<2;++t) if(t==0 || !(m&(1u<<13))) {
                cnt[t][0]+=lo; cnt[t][1]+=hi; cnt[t][2]+=lo&&hi;
            }
            if(lo || hi) common&=m;
            U bit=m&-m, next=m+bit;
            m=next|(((next^m)>>2)/bit);
        }
        cout<<"direct k="<<k<<" full(low,high,both)="<<cnt[0][0]<<","
            <<cnt[0][1]<<","<<cnt[0][2]<<" deleted="<<cnt[1][0]<<","
            <<cnt[1][1]<<","<<cnt[1][2];
        if(k==12) {
            cout<<" common-positions:";
            for(int i=0;i<27;++i) if(common&(1u<<i)) cout<<" "<<i;
        }
        cout<<"\n";
    }
}

// Encode (order, subset) in one unsigned integer. The order occupies
// the high bits, so max chooses a longest path and keeps its witness.
U reflect(U state) {
    U m=state&all, ans=state&~all;
    while(m) { ans|=1u<<(26-__builtin_ctz(m)); m&=m-1; }
    return ans;
}
bool audited(U state, bool high, int l, int r) {
    U m=state&all;
    assert((state>>27)==12 && __builtin_popcount(m)==12);
    assert((m>>l)<<l==m && !(m>>(r+1)));
    assert(traversal(m,high));
    return true;
}
bool extend(int l,int x) {
    int r=26-l;
    w[l]=x; w[r]=(12-x)%8;
    U lo=H[l][l]=vertex[l];
    for(int j=l+1;j<r;++j) {
        U h=H[l+1][j];
        if(red[x][w[j]]) {
            H[l][j]=max(h,lo+vertex[j]);
            lo=max(lo,h+vertex[l]);
            if(H[l][j]>=12*unit) return audited(H[l][j],true,l,r);
            if(lo>=12*unit) return audited(lo,false,l,r);
        } else H[l][j]=h;
    }
    H[l][r]=red[x][w[r]] ? lo+vertex[r] : reflect(lo);
    return H[l][r]>=12*unit && audited(H[l][r],true,l,r);
}
struct Stats { I total=0, certificates=0, excluded=0, surviving=0; };
void enumerate(int h,I ways,Stats &s) {
    if(!h) {assert(ways==1); ++s.surviving; return;}
    for(int x=0;x<8;++x) if(rem[x]) {
        assert((ways*rem[x])%h==0);
        I child=ways*rem[x]/h;
        if(extend(h-1,x)) { ++s.certificates; s.excluded+=child; }
        else { --rem[x]; enumerate(h-1,child,s); ++rem[x]; }
    }
}
int main() {
    direct_check();
    for(int i=0;i<27;++i) vertex[i]=unit+(1u<<i);
    for(int x=0;x<8;++x) for(int y=0;y<8;++y) {
        int d=(x+8-y)%8;
        red[x][y]=d!=1 && d!=4 && d!=7;
    }
    map<pair<char,int>,Stats> totals;
    char family; int c; I ways;
    while(cin>>family>>c>>ways) {
        assert(c==1 || c==3 || c==5);
        int h=(27-c)/2;
        for(auto &k:rem) cin>>k;
        U center=0;
        for(int j=h;j<h+c;++j) {
            w[j]=2; center+=vertex[j]; H[h][j]=center;
        }
        Stats &s=totals[{family,c}];
        s.total+=ways;
        enumerate(h,ways,s);
        assert(s.total==s.excluded+s.surviving);
    }
    for(auto const &[key,s]:totals)
        cout<<"audit "<<key.first<<" "<<key.second<<" "<<s.total<<" "
            <<s.certificates<<" "<<s.excluded<<" "<<s.surviving<<"\n";
}
'''
with tempfile.TemporaryDirectory() as tmp:
    exe = os.path.join(tmp,'audit')
    cc = next(p for s in ('c++','g++','clang++') if (p:=shutil.which(s)))
    subprocess.run([cc,'-std=c++17','-O3','-x','c++','-','-o',exe],
                   input=src,text=True,check=True)
    out = subprocess.run([exe],input='\n'.join(cases)+'\n',text=True,
                         capture_output=True,check=True,timeout=255).stdout
print("audit columns: family c full_words checked_partial_witnesses excluded survivors")
print(out,end='')
seen = {}
for line in out.splitlines():
    if line.startswith("audit "):
        _,f,c,total,certs,excluded,surviving = line.split()
        seen[f,int(c)] = int(total)
        assert int(total)==int(excluded)+int(surviving)
assert seen == dict(expected)

u = tuple(map(int,'0505053535666'))
w = u+(2,)+tuple((4-x)%8 for x in u[::-1])
for v in [w,w[:13]+w[14:]]:
    blue = {(i,j) for i,j in combinations(range(len(v)),2) if abs(v[i]-v[j]) in (1,4,7)}
    tri = sum((i,j) in blue and (j,k) in blue and (i,k) in blue
              for i,j,k in combinations(range(len(v)),3))
    print("word, blue edges, max blue degree, triangles:", ''.join(map(str,v)),
          len(blue),max(sum(i in e for e in blue) for i in range(len(v))),tri)
```
