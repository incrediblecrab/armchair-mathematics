```python
import base64,zlib,tempfile,subprocess
from pathlib import Path
import numpy as np
from collections import Counter
lib=r'''
import base64,zlib,tempfile,subprocess
from pathlib import Path
import numpy as np
from math import comb
packed="c-jTQ0k)zb006*;fPjQTNJL~>N@iAkD%b9RvYi1L1P}p)0b&5>ASZw_zzV=55GAN2kP1i#wi?t1m>t+V;10kI;NU@b2A3Z60~i7r5(rl?Kfo)3^ak$_SbrJB8DSY0nW(Z#WlCqpX4YlxIUA>JnzLujV#?A7A_6gmq=1w|+CyGKsiCT&-oe_!V+-30yiV{D;VZ%ThUp8xE5ZyBj+j8qA?uM#$hW8;(Kw@LLTN#t73UmNfw{yRg~b+^8tXka2kblC4!8^WGU8#v;f}8}p8xP8;rPwD%9YKv%WadpHg7{77eXt-B-v;pYN8LM_GH%(*O5~o!%V`1+#;FZ<h78$l`=(zp_Qe|QPWV{Qg^1lr%j;kNY4}PXF5juTv(wQubFgACZ><9ZkX-Zp=ZsNbrZWK_F7r|72FiU7Rnbs6d@L4;$qLG=ceQK!uLJ*S3X33P5k!Z_l3{@Ho|Rezv<&9q|LmF(u?XSWFyo`=uVi6u!Css;xvoyDK4?Bno_l;pUU=G$+p^s>M&K!qndtF_tFGuN9iWnMi~}W2W75mH!62m{-KUfb&9G>>iky2qQbweowjb?Hc{83HaG2G`m*TotJ_a~UW|L0Lp06Xv|sD~tbg0nV!PFze|wjl|GMMi+MhqJzWMzJ|Drv)"
cpp=r"""
#include <bits/stdc++.h>
using namespace std; using U=uint64_t;
U bad[57][57][57]; int t[13],sp[]={0,0,1,2,4,7,12,15,22,26,35,40,52,54};
void dfs(int d,U m,U av){
 if(d==13){fwrite(&m,8,1,stdout);return;}
 static int ix[]={0,12,1,11,2,10,3,9,4,8,5,7,6};
 int k=ix[d],l=0,h=56;
 for(int j=0;j<d;j++){int i=ix[j];if(i<k)l=max(l,t[i]+sp[k-i+1]);else h=min(h,t[i]-sp[i-k+1]);}
 if(l>h)return;
 U b=av&((2ULL<<h)-(1ULL<<l));
 while(b){int x=__builtin_ctzll(b);b&=b-1;U a=av&~(1ULL<<x);
 for(int j=0;j<d;j++)for(int i=0;i<j;i++)a&=~bad[x][t[ix[j]]][t[ix[i]]];
 t[k]=x;dfs(d+1,m|(1ULL<<x),a);}
}
int C[57][6],K; vector<int> id,stamp,score;int groupid;
int key(int *a){int r=1;for(int j=1;j<=5;j++)r+=C[a[j]-a[0]-1][j];return r;}
void init(){
 for(int i=0;i<=56;i++){C[i][0]=1;for(int j=1;j<=min(5,i);j++)C[i][j]=(j==i?1:C[i-1][j-1]+C[i-1][j]);}
 K=C[56][5]+1;id.resize(K);stamp.resize(K);score.resize(K); int a[6]={},b[6],c[6];
 for(a[5]=5;a[5]<=56;a[5]++)for(a[4]=4;a[4]<a[5];a[4]++)for(a[3]=3;a[3]<a[4];a[3]++)
 for(a[2]=2;a[2]<a[3];a[2]++)for(a[1]=1;a[1]<a[2];a[1]++){
 int u=0,g=0;for(int v:a){u|=1<<(v%7);g=gcd(g,v);}if(__builtin_popcount(u)!=6)continue;
 for(int j=0;j<6;j++){b[j]=a[j]/g;c[j]=(a[5]-a[5-j])/g;}id[key(a)]=key(lexicographical_compare(c,c+6,b,b+6)?c:b);}
}
int main(int argc,char **argv){
 if(argc==1){
 unsigned char s[4]={};while(fread(s+1,1,3,stdin)==3){
 for(int g=1;g*s[3]<=56;g++)for(int a=0;a+g*s[3]<=56;a++)for(int r=0;r<2;r++){
 array<int,4> v;for(int j=0;j<4;j++)v[j]=a+g*(r?s[3]-s[j]:s[j]);sort(v.begin(),v.end());
 do{bad[v[0]][v[1]][v[2]]|=1ULL<<v[3];}while(next_permutation(v.begin(),v.end()));}}
 dfs(0,0,(1ULL<<57)-1);return 0;}
 init();U m;int a[13],v[6];vector<array<int,6>> subs;
 for(int z=0;z<(1<<13);z++)if(__builtin_popcount((unsigned)z)==6){array<int,6>s;int k=0;for(int j=0;j<13;j++)if(z>>j&1)s[k++]=j;subs.push_back(s);}
 while(fread(&m,8,1,stdin)==1){groupid++;int k=0;
 while(m){a[k++]=__builtin_ctzll(m);m&=m-1;}assert(k==13);
 for(auto &s:subs){for(int j=0;j<6;j++)v[j]=a[s[j]];int h=id[key(v)];if(h&&stamp[h]!=groupid){stamp[h]=groupid;score[h]++;}}}
 fwrite(score.data(),4,K,stdout);
}
"""
def setup(d):
    p=Path(d);(p/"m.cpp").write_text(cpp)
    exe=str(p/"m")
    subprocess.run(["g++","-O3","-std=c++17",str(p/"m.cpp"),"-o",exe],check=True)
    data=zlib.decompress(base64.b85decode(packed))
    assert len(data)==226*3
    return exe,np.frombuffer(subprocess.run([exe],input=data,stdout=subprocess.PIPE,check=True).stdout,dtype=np.uint64)
def placements(S):
    D=S[-1]
    return {sum(1<<(a+g*j) for j in T) for T in (S,tuple(D-i for i in S[::-1])) for g in range(1,56//D+1) for a in range(57-g*D)}
def cut(masks,S):
    out=np.zeros(len(masks),dtype=bool)
    for m in placements(S):out |= ((masks&m)==m)
    return out
def scores(exe,M):
    return np.frombuffer(subprocess.run([exe,"s"],input=M.tobytes(),stdout=subprocess.PIPE,check=True).stdout,dtype=np.int32)
def decode(h):
    h=int(h)-1;out=[]
    for j in range(5,0,-1):
        a=j-1
        while comb(a+1,j)<=h:a+=1
        h-=comb(a,j);out.append(a+1)
    return (0,*reversed(out))
'''
exec(lib)
print("Rebuildable mask enumerator payload:",base64.b85encode(zlib.compress(lib.encode(),9)).decode(),flush=True)
with tempfile.TemporaryDirectory() as d:
    exe,M=setup(d)
    f=cut(M,(0,3,4,10,13))
    cells=Counter()
    for m,b in zip(M,f):
        m=int(m);i=(m&-m).bit_length()-1;j=m.bit_length()-1
        cells[i,j,int(b)]+=1
    print("Conditional superset by (first,last): (without,with reported new five):",
          {(i,j):(cells[i,j,0],cells[i,j,1]) for i,j,_ in sorted(cells)},flush=True)
    A=M[~f]
    sc=scores(exe,A)
    nz=np.flatnonzero(sc)
    top=sorted(nz,key=lambda i:(-sc[i],i))[:45]
    print("Eligible affine classes occurring:",len(nz),"top distinct oriented-mask frequencies:",[(decode(i),int(sc[i])) for i in top],flush=True)
    low=[(0,1,3,6,11,12),(0,1,5,10,11,13),(0,1,3,12,13,16),(0,1,10,11,12,16),(0,3,4,6,8,16),(0,3,4,8,13,16),(0,3,6,8,12,16),(0,4,5,6,8,16),(0,4,5,8,10,16),(0,1,5,9,11,17),(0,2,4,5,8,17),(0,2,4,5,13,17),(0,2,4,12,13,17),(0,1,2,10,13,18),(0,1,2,12,13,18),(0,1,3,5,9,18),(0,1,3,12,13,18),(0,1,5,10,16,18),(0,1,9,12,13,18),(0,1,10,13,16,18),(0,2,3,12,13,18),(0,2,5,6,10,18),(0,2,6,10,15,18)]
    covered=np.zeros(len(A),dtype=bool)
    for S in low:covered|=cut(A,S)
    print("Short differential passes with positive frequency:",[(S,int(cut(A,S).sum())) for S in low if cut(A,S).any()])
    print("Distinct short-six coverage on each anchored window:",Counter(((int(m)&-int(m)).bit_length()-1,int(m).bit_length()-1) for m in A[covered]))
```
