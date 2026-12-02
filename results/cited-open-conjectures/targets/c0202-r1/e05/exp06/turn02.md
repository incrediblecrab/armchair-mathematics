```python
import os, shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;
using U = uint64_t;
U mask(int k) { return (U(1)<<k)-1; }
U gray(U t) { return t^(t>>1); }
U inv(U x) { for(int s=1;s<64;s*=2) x^=x>>s; return x; }
bool first(U t,int n) {
    U x=gray(t);
    for(int i=1;i<n;i++) {
        x=((x<<1)&mask(n))|(x>>(n-1));
        if(inv(x)<t) return false;
    }
    return true;
}
bool mismatch(U a,U b) { U d=a^b; return (d&(d+1))!=0; }
struct S { U lo=0,hi=0,num=0,nonunit=0,bad=0,wa=0,wb=0; };
S offset(S x,U delta) {
    if(x.num) { x.lo+=delta; x.hi+=delta; }
    if(x.bad) { x.wa+=delta; x.wb+=delta; }
    return x;
}
S join(S x,S y) {
    if(!x.num) return y;
    if(!y.num) return x;
    assert(x.hi<y.lo);
    bool b=mismatch(x.hi,y.lo);
    if(!x.bad && b) { x.wa=x.hi; x.wb=y.lo; }
    if(!x.bad && !b && y.bad) { x.wa=y.wa; x.wb=y.wb; }
    x.bad+=y.bad+b;
    x.nonunit+=y.nonunit+(y.lo-x.hi>1);
    x.hi=y.hi; x.num+=y.num;
    return x;
}

int N,H,F,epoch=0;
U Q; // fixed H-bit rank prefix
int seen[55][55][2], trans[55][2], accept[55];
S memo[55][55][2];
U prefixes=0,states=0;

// If the longest proper border l reaches H, the prefix of length j
// has period j-l <= H; the fixed head then determines the entire prefix.
pair<U,int> reference(int j,int l) {
    if(l<H) return {Q,H};
    int d=j-l;
    assert(1<=d && d<=H);
    U r=Q,x=gray(Q);
    for(int i=H;i<j;i++) {
        int bit=(x>>(H-1-i%d))&1;
        r=(r<<1)|((r&1)^bit);
    }
    return {r,j};
}
bool border(U r,int len,int k) {
    U m=mask(k);
    return ((r&m)^(((r>>k)&1)?m:0))==(r>>(len-k));
}
int advance_state(int j,int l,int x) {
    if(l<H && trans[l][x]!=-2) return trans[l][x];
    auto [r,len]=reference(j,l);
    U pre=r>>(len-l);
    int best=0;
    // The active rotation starts are exactly the borders of the current
    // prefix, including the empty border for a newly starting rotation.
    for(int k=l;k>=0;k--) if(border(pre,l,k)) {
        int pk=(r>>(len-k))&1, next=(r>>(len-k-1))&1;
        if((pk^x)<next) { best=-1; break; }
        if((pk^x)==next) best=max(best,k+1);
    }
    if(l<H) trans[l][x]=best;
    return best;
}
int terminal(int l) {
    if(l<H && accept[l]!=-1) return accept[l];
    auto [r,len]=reference(N,l);
    U pre=r>>(len-l);
    int ok=1;
    // At prime width, for a nonconstant word with a border of length k,
    // the suffix of length N-k cannot ALSO match the prefix of that
    // length (that would give rotational period k). It compared larger
    // without wrapping. After the border, its comparison is reversed
    // precisely when the border has odd parity.
    for(int k=1;k<=l;k++)
        if(border(pre,l,k) && !((r>>(len-k))&1)) { ok=0; break; }
    if(l<H) accept[l]=ok;
    return ok;
}
S solve(int j,int l,int p,U low,U high) {
    bool full=low==0 && high==mask(N-j);
    if(full && seen[j][l][p]==epoch) return memo[j][l][p];
    S out;
    if(j==N) {
        if(terminal(l)) out.num=1;
    } else {
        U half=U(1)<<(N-j-1);
        for(int bit=0;bit<=1;bit++) {
            U base=bit*half;
            if(high<base || low>=base+half) continue;
            int z=advance_state(j,l,p^bit);
            if(z>=0) out=join(out,offset(solve(j+1,z,bit,max(low,base)-base,
                                   min(high,base+half-1)-base),base));
        }
    }
    if(full) { seen[j][l][p]=epoch; memo[j][l][p]=out; ++states; }
    return out;
}
S scan(int n,U a,U b) {
    N=n; H=(n+1)/2; F=n-H;
    S out;
    for(U q=a>>F;q<=b>>F;q++) {
        bool ok=true; int l=0;
        for(int k=H-1;k>=1;k--) {
            U m=mask(k);
            U rr=(q&m)^(((q>>k)&1)?m:0), head=q>>(H-k);
            if(rr<head) { ok=false; break; }
            if(rr==head) l=max(l,k);
        }
        if(!ok) continue;
        Q=q; ++epoch; ++prefixes;
        for(int k=0;k<H;k++) { trans[k][0]=trans[k][1]=-2; accept[k]=-1; }
        U base=q<<F;
        out=join(out,offset(solve(H,l,q&1,max(a,base)-base,
                                  min(b,base+mask(F))-base),base));
    }
    return out;
}
void check(int n,U a,U b) {
    S slow;
    for(U t=a;t<=b;t++) if(first(t,n)) slow=join(slow,S{t,t,1});
    S fast=scan(n,a,b);
    assert(slow.num==fast.num && slow.lo==fast.lo && slow.hi==fast.hi &&
           slow.nonunit==fast.nonunit && slow.bad==fast.bad);
    // Also compare individual membership decisions for small widths.
    if(n<=13) for(U t=a;t<=b;t++) assert(scan(n,t,t).num==first(t,n));
    cout<<"direct check "<<n<<" ["<<a<<","<<b<<"] minima "<<fast.num<<endl;
}
int main() {
    for(int n:{7,11,13,17,19}) check(n,1,(U(1)<<(n-1))-1);
    S c=scan(9,30,34); // Independently check this specific control directly.
    vector<U> control;
    for(U t=30;t<=34;t++) if(first(t,9)) control.push_back(t);
    assert((control==vector<U>{30,33,34}) && c.num==3 && !c.bad);
    cout<<"control 9: 30 33 34"<<endl;

    vector<pair<U,U>> gaps;
    U prev=0,count=0,fail52=0; constexpr U M=(1u<<26)-1;
    auto lift=[&](U q) {
        U r=0;
        for(int j=25;j>=0;j--) r=(r<<2)|(2-((q>>j)&1));
        if(count && mismatch(prev,r)) {
            ++fail52;
            if(q!=0) gaps.emplace_back(prev,r);
        }
        ++count; prev=r;
    };
    for(U q=M;q>=(1u<<25);q--) {
        U v=q; int j=1;
        for(;j<26;j++) {
            v=(((v<<1)&M)^((v>>25)*(M-1)))|(v&1);
            if(v>q) break;
        }
        if(j==26) lift(q);
    }
    lift(0);
    assert(count==2581428 && fail52==317 && gaps.size()==316);
    sort(gaps.begin(),gaps.end(),[](auto a,auto b){
        return a.second-a.first<b.second-b.first;});
    prefixes=states=0;
    U inside=0,pairs=0,nonunit=0,bad=0,split=0,minin=~U(0),maxin=0;
    for(unsigned i=0;i<gaps.size();i++) {
        auto [a,b]=gaps[i];
        assert(first(a,53) && first(b,53));
        S s=scan(53,a,b);
        assert(s.num>=2 && s.lo==a && s.hi==b);
        inside+=s.num-2; pairs+=s.num-1; nonunit+=s.nonunit;
        bad+=s.bad; split+=(s.num>2);
        minin=min(minin,s.num-2); maxin=max(maxin,s.num-2);
        if(s.bad) {
            U A=gray(s.wa),B=gray(s.wb),v=B; int dist=54;
            for(int j=0;j<53;j++) {
                dist=min(dist,__builtin_popcountll(A^v));
                v=((v<<1)&mask(53))|(v>>52);
            }
            cout<<"WITNESS old "<<a<<" "<<b<<" new "<<s.wa<<" "<<s.wb
                <<" displayed "<<__builtin_popcountll(A^B)<<" rotational "<<dist<<endl;
            break;
        }
        if(i==0 || i>=314) cout<<"interval "<<i+1<<" bounds "<<a<<" "<<b
            <<" interior minima "<<s.num-2<<" nonunit edges "<<s.nonunit<<endl;
        if(i==314) cout<<"315 small totals "<<inside<<" "<<pairs<<" "<<nonunit<<endl;
    }
    cout<<"split,interiors,pairs,nonunit,bad,mininterior,maxinterior: "
        <<split<<" "<<inside<<" "<<pairs<<" "<<nonunit<<" "<<bad<<" "
        <<minin<<" "<<maxin<<endl;
    cout<<"feasible head blocks, cached states: "<<prefixes<<" "<<states<<endl;
}
'''
cc = shutil.which("g++") or shutil.which("clang++")
if cc is None:
    print("C++ compiler unavailable")
else:
    with tempfile.TemporaryDirectory() as d:
        f=Path(d)/"scan.cpp"
        f.write_text(src)
        exe=Path(d)/"scan"
        subprocess.run([cc,"-O3","-std=c++17",str(f),"-o",str(exe)],check=True)
        subprocess.run([str(exe)],check=True)
```
