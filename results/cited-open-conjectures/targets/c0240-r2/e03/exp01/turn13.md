```python
from itertools import combinations_with_replacement
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

# The three outstanding c=7 instances are all C=K union (1+K) union
# {2}, K={0,m,2m}, n=3m. For m>=7 any triple sum is a+j*m with
# 0<=a<=6, so equality depends only on a and j mod 3. Check directly
# against m=7, then print a rank-verified certificate for that instance.
def signature(m):
    C = (0,m,2*m,1,m+1,2*m+1,2)
    labels = {}
    return tuple(labels.setdefault(sum(t) % (3*m),len(labels))
                 for t in combinations_with_replacement(C,3))

assert all(signature(m)==signature(7) for m in (17,18,21))
print("51,54,63: identical labeled ternary signature to n=21;",
      "distinct triple sums",len(set(signature(7))),flush=True)

# Extend the unrestricted order scan. First try an integer upper bound
# derived without enumerating the cube. In a singleton-free mask clique
# choose a member with minimum witness count r. Every hole is in one
# of its r windows and has >=r witnesses. In a fixed window the number
# of eligible k-holes is at most both choose(c,k) and
# floor(sum_{t!=0} choose(|C intersect (C+t)|,k)/(r-1)).
# The empty hole is counted in all r windows. Test all possible r.
# If that bound fails, try a binary basis on the smaller side and check
# every rank by an independent elimination. A failed trial is NOT a
# negative result: print both the actual base and its unresolved side.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using U=uint32_t;
using L=long long;
int n;
U full;
L cn[33][33];
int low(U x){return __builtin_ctz(x);}
int pop(U x){return __builtin_popcount(x);}
int parity(U x){return __builtin_parity(x);}
U bit(int i){return U(1)<<i;}
U rot(U x,int t){return t?((x<<t)&full)|(x>>(n-t)):x;}

bool coarse(U C){
    int c=pop(C), largest=0, hist[33]={};
    for(int t=1;t<n;++t){
        int l=pop(C&rot(C,t));
        ++hist[l]; largest=max(largest,l);
    }
    L bound=L(1)<<c, moments[33]={};
    for(int l=0;l<=largest;++l) if(hist[l])
        for(int k=0;k<=l;++k) moments[k]+=hist[l]*cn[l][k];
    // For r>largest a nonempty hole has at most one point. If r>c,
    // only the empty hole qualifies. These cases are below the star.
    if(n+1>bound) return false;
    for(int r=2;r<=min(c,largest);++r){
        L A=0;
        for(int k=0;k<=largest;++k)
            A+=min(cn[c][k],moments[k]/(r-1));
        if(1+r*(A-1)>bound) return false;
    }
    return true;
}

bool basis(U W,int tries, bool emit=false){
    int d=pop(W), pts[20],p=0,inc[33][20],fix[33]={};
    for(U u=W;u;u&=u-1){int i=low(u);pts[p]=i;fix[i]=bit(p++);}
    vector<int> free;
    for(int i=0;i<n;++i){
        if(!fix[i]) free.push_back(i);
        for(int j=0;j<d;++j) inc[i][j]=(i-pts[j]+n)%n;
    }
    struct Checks{int k; U a[20];};
    array<Checks,33> initial{};
    U mask=bit(d)-1;
    for(int t=0;t<n;++t){
        U missing=mask;
        for(int j=0;j<d;++j) missing &= ~U(fix[(t+pts[j])%n]);
        while(missing){
            initial[t].a[initial[t].k++]=missing&-missing;
            missing&=missing-1;
        }
    }
    mt19937 rng(W^(U(n)*2654435761u));
    for(int trial=0;trial<tries;++trial){
        auto chk=initial;
        U col[33];
        for(int i=0;i<n;++i) col[i]=fix[i];
        shuffle(free.begin(),free.end(),rng);
        bool ok=true;
        for(int i:free){
            U piv[20]={};
            for(int j=0;j<d;++j){
                const auto &h=chk[inc[i][j]];
                assert(h.k>0);
                if(h.k!=1) continue;
                U row=h.a[0]|bit(d);
                while(row&mask){
                    int k=low(row&mask);
                    if(piv[k]) row^=piv[k];
                    else {piv[k]=row;row=0;break;}
                }
                if(row){ok=false;break;}
            }
            if(!ok) break;
            int idx[20];
            U x=0;
            bool found=false;
            for(int attempt=0;attempt<24 && !found;++attempt){
                x=(rng()&mask)|bit(d);
                for(int k=d-1;k>=0;--k)
                    if(parity(piv[k]&x)) x^=bit(k);
                x&=mask;
                found=true;
                for(int j=0;j<d;++j){
                    const auto &h=chk[inc[i][j]];
                    int k=0;
                    while(k<h.k && !parity(h.a[k]&x)) ++k;
                    if(k==h.k){found=false;break;}
                    idx[j]=k;
                }
            }
            if(!found){ok=false;break;}
            col[i]=x;
            for(int j=0;j<d;++j){
                auto &h=chk[inc[i][j]];
                U y=h.a[idx[j]];
                h.a[idx[j]]=h.a[--h.k];
                for(int k=0;k<h.k;++k)
                    if(parity(h.a[k]&x)) h.a[k]^=y;
            }
        }
        if(ok){
            for(int t=0;t<n;++t){
                U piv[20]={};
                int rank=0;
                for(int j=0;j<d;++j){
                    U x=col[(t+pts[j])%n];
                    while(x){
                        int k=low(x);
                        if(piv[k]) x^=piv[k];
                        else {piv[k]=x;++rank;break;}
                    }
                }
                assert(rank==d);
            }
            if(emit){
                printf("n=%d C=%u verified columns:",n,W);
                for(int i=0;i<n;++i) printf(" %u",col[i]);
                puts("");fflush(stdout);
            }
            return true;
        }
    }
    return false;
}
int main(){
    for(int i=0;i<=32;++i){
        cn[i][0]=cn[i][i]=1;
        for(int j=1;j<i;++j) cn[i][j]=cn[i-1][j]+cn[i-1][j-1];
    }
    n=21;full=bit(n)-1;
    U C=bit(0)|bit(7)|bit(14)|bit(1)|bit(8)|bit(15)|bit(2);
    assert(basis(C,2048,true));
    puts("ALL_CYCLIC_ORDERS_c7_ALPHA_128_OPT_SURPLUS_0");fflush(stdout);
    auto start=chrono::steady_clock::now();
    for(n=23;n<=27;++n){
        full=bit(n)-1;
        vector<bool> seen(bit(n),false);
        U lookup[33][4][256]={};
        vector<int> units;
        for(int a=1;a<n;++a) if(gcd(a,n)==1){
            units.push_back(a);
            for(int j=0;j<4;++j) for(int x=1;x<256;++x)
                lookup[a][j][x]=lookup[a][j][x&(x-1)]|bit(((8*j+low(x))*a)%n);
        }
        L classes=0,orient=0,direct=0,coded=0,unresolved=0;
        bool complete=true;
        U m;
        for(m=1;m<full;m+=2){
            if((m&65535)==1 && chrono::steady_clock::now()-start>chrono::seconds(229)){
                complete=false;break;
            }
            int d=pop(m);
            if(d<4 || 2*d>n || seen[m]) continue;
            for(int a:units){
                U z=0;
                for(int j=0;j<4;++j) z|=lookup[a][j][(m>>(8*j))&255];
                for(int t=0;t<n;++t){seen[z]=true;z=rot(z,1);}
            }
            ++classes;
            // Each C of size >=8 occurs once. At the middle size each
            // complement is already covered by its own affine class.
            U pending[2];int k=0;
            if(d>=8){++orient;if(coarse(m)) ++direct;else pending[k++]=m;}
            if(2*d<n){++orient;if(coarse(full^m)) ++direct;else pending[k++]=full^m;}
            if(k){
                if(basis(m,20)) coded+=k;
                else{
                    unresolved+=k;
                    for(int i=0;i<k;++i){
                        printf("SURVIVOR n=%d Cmask=%u Bmask=%u\n",n,pending[i],full^pending[i]);
                    }
                    fflush(stdout);
                }
            }
        }
        assert(orient==direct+coded+unresolved);
        printf("n=%d complete=%d next_m=%u smaller_classes=%lld orientations_c>=8=%lld "
               "overlap_bounds=%lld rank_certificates=%lld unresolved=%lld\n",
               n,complete,m,classes,orient,direct,coded,unresolved);
        fflush(stdout);
        if(!complete) break;
    }
}
'''
with TemporaryDirectory() as td:
    p, exe = Path(td)/"test.cpp", Path(td)/"test"
    p.write_text(src,encoding="ascii")
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-march=native",str(p),"-o",str(exe)],
                   check=True,timeout=35)
    subprocess.run([str(exe)],check=True,timeout=246)
```
