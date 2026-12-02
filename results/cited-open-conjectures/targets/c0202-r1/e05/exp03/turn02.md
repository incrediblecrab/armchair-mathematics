```python
from pathlib import Path
from collections import Counter
import subprocess, shutil

work = Path("/tmp/dd-minrank-l4_yp_qz")
if not all((work / f"n{n}.dag").is_file() for n in (38, 43)):
    print("Prior DAG files unavailable; regeneration needed.")
else:
    # Independent verifier: neither calls the builder nor uses its periodic
    # thresholds. For each split x=AB, F(A,B) := rk(AB) <= rk(BA) is downward
    # closed in rk(A) and upward closed in rk(B). Indeed, fix B and compare A
    # to the first |A| symbols of B^infinity. At their first mismatch, AB has
    # A's symbol while BA still has the periodic symbol. A tie is one boundary
    # value. Exchanging A and B gives the other monotonicity.
    #
    # At a DAG node, all reaching prefixes can be combined with all accepted
    # suffixes. Split reaching prefixes by their last rank bit c: the standalone
    # rank of B is the suffix's numerical value if c=0 and its complement if
    # c=1. Check the actual rotation for the worst corner of each rectangle.
    checker = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
using I=uint32_t;
void need(bool b){if(!b){cerr<<"invalid certificate\n";exit(2);}}
I word(istream &f){I x;f.read((char*)&x,4);need(bool(f));return x;}
U mask(int n){return (U(1)<<n)-1;}
U gray(U t){return t^(t>>1);}
U rankof(U x){U t=0;while(x){t^=x;x>>=1;}return t;}
struct V{I child[2]={};int k=0;U lo=0,hi=0,cnt=0;array<U,2> plus={};};
int main(int argc,char**argv){
 for(int arg=1;arg<argc;arg++){
    ifstream f(argv[arg],ios::binary);
    need(word(f)==0x44444731);int n=word(f),K=word(f);
    need(n>=2&&n<60&&K>0&&K<n&&K<30);
    vector<U> checks(n);
    auto check=[&](U t,int j){
        U x=gray(t),y=((x<<j)&mask(n))|(x>>(n-j));
        if(t>rankof(y)){cerr<<"nonminimum "<<n<<" "<<t<<" "<<j<<"\n";exit(3);}
        checks[j]++;
    };
    U total=0;
    for(I p=0;p<(I(1)<<(K-1));p++){
        I sz=word(f),root=word(f);need(sz>=2&&root<sz);
        vector<V> v(sz);v[1].cnt=1;
        for(I i=2;i<sz;i++){
            I a=word(f),b=word(f);need((a||b)&&a<i&&b<i);
            V &z=v[i];z.child[0]=a;z.child[1]=b;
            int k=a?v[a].k:v[b].k;
            need(k<n&&(!a||!b||v[a].k==v[b].k));
            U half=U(1)<<k;
            z.k=k+1;z.cnt=v[a].cnt+v[b].cnt;
            z.lo=a?v[a].lo:half+v[b].lo;
            z.hi=b?half+v[b].hi:v[a].hi;
        }
        if(!root){need(sz==2);continue;}
        V &z=v[root];need(z.k==n-K);
        U first=(U(p)<<z.k)+z.lo,last=(U(p)<<z.k)+z.hi;
        need(first>=1&&last<(U(1)<<(n-1)));total+=z.cnt;
        for(int j=1;j<K;j++){check(first,j);check(last,j);}
        z.plus[p&1]=U(p)+1;
        for(I i=sz;i-->2;){
            V &u=v[i];
            U best=max(u.plus[0],u.plus[1]);need(best>0);
            for(int c=0;c<2;c++)if(u.plus[c]){
                U prefix=u.plus[c]-1;need((prefix&1)==U(c));
                check((prefix<<u.k)+(c?u.hi:u.lo),n-u.k);
            }
            for(int b=0;b<2;b++)if(u.child[b]>1){
                U q=2*(best-1)+b+1;
                auto &w=v[u.child[b]].plus[b];w=max(w,q);
            }
        }
    }
    need(f.peek()==EOF);
    U burn=0;for(int j=0;j<n;j++)burn+=U(1)<<gcd(j,n);
    need(burn%n==0&&total==burn/n-2);
    for(int j=1;j<n;j++)need(checks[j]>0);
    cout<<"sound and complete n="<<n<<" nonconstant="<<total
        <<" actual rotation corner checks="<<accumulate(checks.begin(),checks.end(),U(0))<<"\n";
 }
}
'''
    (work / "sound.cpp").write_text(checker)
    subprocess.run([shutil.which("c++") or "g++", "-std=c++17", "-O3",
                    "sound.cpp", "-o", "sound"], cwd=work, check=True)
    subprocess.run(["./sound", "n38.dag", "n43.dag"], cwd=work, check=True)

    def rk(x):
        t = 0
        while x:
            t ^= x
            x >>= 1
        return t

    def gray(t):
        return t ^ (t >> 1)

    def rot(x, j, n):
        return ((x << j) & ((1 << n) - 1)) | (x >> (n - j))

    rows = [tuple(map(int, line.split())) for line in
            (work / "n38.dag.bad.tsv").read_text().splitlines()]
    assert len({a for a, *_ in rows}) == len(rows)
    q = 1 << 19
    roots = {}
    mismatches = []
    for a,b,p,w,h,d in rows:
        if p == 19:
            r = a >> 19
            assert a == (r+1)*(q-1) and r & 1
            assert gray(r).bit_count() == w
            roots[r] = b
            if b != (r+1)*(q+1):
                mismatches.append((r,a,b))
    # Enumerate primitive odd-weight length-19 roots independently, using
    # that 19 is prime; omit 1^19, whose period is one.
    expected_roots = {r for r in range(1, q, 2) if gray(r) != q-1 and
                      all(r <= rk(rot(gray(r), j, 19)) for j in range(1,19))}
    assert set(roots) == expected_roots
    print("all odd-weight primitive squared roots:", len(roots))
    print("successor formula b=(r+1)*(2^19+1) mismatches:",
          len(mismatches), "first:", mismatches[:8])
    print("distance histogram (displayed, rotational):",
          sorted(Counter((h,d) for a,b,p,w,h,d in rows).items()))
    print("other periods:", [row for row in rows if row[2]!=19])
    a,b,*_ = rows[0]
    print("first exempt check, ranks and words:", a, b,
          f"{gray(a):038b}", f"{gray(b):038b}")
    print("minimum rotation ranks:", *(min(rk(rot(gray(t),j,38)) for j in range(38))
                                         for t in (a,b)))
    print("intervening ranks and left-shift-19 witnesses:",
          [(t,rk(rot(gray(t),19,38))) for t in range(a+1,b)])
```
