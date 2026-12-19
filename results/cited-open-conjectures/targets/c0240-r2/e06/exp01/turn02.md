```python
# Exhaustive cyclic baseline. Count affine classes once, not random masks.
# A certificate for any success is recoverable as the first passing (s,g)
# in increasing lexicographic order; its rows are g << i, 0 <= i < b+s.
import shutil, subprocess, tempfile
from pathlib import Path

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using W = uint32_t;
constexpr W U = 0x7fffffffU;
int deg(W x) { return 31-__builtin_clz(x); }
W pmul(W a,W b) {
    W c=0;
    while(b) { if(b&1)c^=a; a<<=1; b>>=1; }
    return c;
}
W remp(W a,W b) {
    while(a && deg(a)>=deg(b)) a^=b<<(deg(a)-deg(b));
    return a;
}
vector<W> gen[32];
void init() {
    vector<W> fac={3};
    for(W i=33;i<64;i+=2) if(!remp(U+2,i)) fac.push_back(i);
    assert(fac.size()==7);
    for(int mask=0;mask<128;mask++){
        W g=1;
        for(int i=0;i<7;i++) if(mask>>i&1) g=pmul(g,fac[i]);
        gen[31-deg(g)].push_back(g);
    }
    for(auto &v:gen) sort(v.begin(),v.end());
}
struct TinySet {
    W a[256]={};
    static unsigned h(W x) {return (x*0x9e3779b9U)>>24;}
    bool add(W x) {
        unsigned i=h(x);
        while(a[i] && a[i]!=x) i=(i+1)&255;
        if(a[i]) return false;
        a[i]=x; return true;
    }
    bool has(W x) const {
        unsigned i=h(x);
        while(a[i] && a[i]!=x) i=(i+1)&255;
        return a[i]!=0;
    }
};
// Returns -1 for deficient window, -2 for forbidden clique, else |D|.
int test(W B,int b,int s,W g) {
    W piv[31]={}, base[3]={};
    int d=0;
    for(int i=0;i<b+s;i++){
        W x=g<<i, y;
        while((y=x&B)){
            int p=deg(y);
            if(!piv[p]) {piv[p]=x; break;}
            x^=piv[p];
        }
        if(!y) {
            if(d==s) return -1;
            assert(x); base[d++]=x;
        }
    }
    assert(d==s);
    if(!s) return 0;
    if(s==2) {base[2]=base[0]^base[1]; d=3;}
    TinySet D;
    W V[93]; int nv=0;
    for(int a=0;a<d;a++){
        W y=base[a];
        for(int t=0;t<31;t++){
            if(D.add(y)) V[nv++]=y;
            y=((y<<1)&U)|(y>>30);
        }
    }
    // Rotation is an automorphism. Some vertex of every forbidden clique
    // can be rotated into base[]. An s=2 obstruction is a triangle in
    // that vertex's open neighborhood, not just a triangle in D.
    for(int a=0;a<d;a++){
        W x=base[a], N[93]; int nn=0;
        for(int j=0;j<nv;j++) if(D.has(x^V[j])){
            if(s==1) return -2;
            N[nn++]=V[j];
        }
        for(int i=0;i<nn;i++) for(int j=i+1;j<nn;j++)
            if(D.has(N[i]^N[j]))
                for(int l=j+1;l<nn;l++)
                    if(D.has(N[i]^N[l]) && D.has(N[j]^N[l])) return -2;
    }
    return nv;
}
struct Summary {
    int count[4]={}, exampleD[3]={};
    W exampleB[3]={}, exampleG[3]={};
    vector<W> misses;
} summary[22];
void inspect(W B,int b) {
    if(b<4 || b>21) return;
    auto &S=summary[b];
    for(int s=0;s<=2;s++) for(W g:gen[b+s]){
        int d=test(B,b,s,g);
        if(d<0) continue;
        ++S.count[s];
        if(!S.exampleG[s] || B<S.exampleB[s]){
            S.exampleB[s]=B; S.exampleG[s]=g; S.exampleD[s]=d;
        }
        return;
    }
    if(++S.count[3]<=12) S.misses.push_back(B);
}
int e[30], a[31], weight;
// Center B by translating its centroid to 0; since 0<b<31 this is unique.
// Multiplication then rotates the exponent necklace on F_31^*. Select its
// unique lexicographically minimal rotation by fixed-weight FKM enumeration.
// Including residue 0 or not does not change the centroid test.
void neck(int t,int p,int ones,int sum,W mask){
    if(ones>weight || ones+31-t<weight) return;
    if(t==31){
        if(30%p==0 && sum%31==0){
            inspect(mask,weight);
            inspect(mask|1U,weight+1);
        }
        return;
    }
    int z=a[t-p];
    a[t]=z;
    neck(t+1,p,ones+z,sum+z*e[t-1],mask|(W(z)<<e[t-1]));
    if(z==0){
        a[t]=1;
        neck(t+1,t,ones+1,sum+e[t-1],mask|(1U<<e[t-1]));
    }
}
int main(){
    init();
    W seen=0; int x=1;
    for(int i=0;i<30;i++){
        assert(!(seen&(1U<<x))); seen|=1U<<x;
        e[i]=x; x=x*3%31;
    }
    assert(x==1 && seen==U-1);
    int total=0;
    for(weight=3;weight<=21;weight++){
        neck(1,1,0,0,0);
        if(weight<4) continue;
        auto &S=summary[weight];
        printf("b=%d  basis/s1/s2/miss=%d,%d,%d,%d",
            weight,S.count[0],S.count[1],S.count[2],S.count[3]);
        for(int s=1;s<=2;s++) if(S.count[s])
            printf("  ex%d=(%u,%u,%d)",s,S.exampleB[s],S.exampleG[s],S.exampleD[s]);
        if(S.count[3] && S.count[3]<=12){
            printf("  missing B masks:");
            for(W m:S.misses) printf(" %u",m);
        }
        puts(""); fflush(stdout);
        for(int c:S.count) total+=c;
    }
    printf("Total affine classes: %d\n",total);
    assert(total==2277311);
}
"""
cc = next((p for x in ("g++", "clang++", "c++") if (p := shutil.which(x))), None)
if cc is None:
    print("No C++ compiler available for exhaustive pass; use vectorized Python next.")
else:
    with tempfile.TemporaryDirectory() as td:
        exe = str(Path(td) / "cyclic31")
        subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                       input=src, text=True, check=True)
        subprocess.run([exe], check=True, timeout=282)
```
