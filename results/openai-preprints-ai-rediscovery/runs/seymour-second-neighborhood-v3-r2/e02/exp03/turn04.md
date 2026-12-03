```python
# Eliminate the unknown number k of missing columns in K_i from the
# aggregate degree test: both sides of that inequality contain -|J_i| k.
# See whether just deleting one internal target suffices for the loss test.
import pathlib, subprocess, tempfile, shutil
src=r'''
#include <algorithm>
#include <cstdio>
#include <vector>
using namespace std;
int pc[64],ei[15],ej[15],p3[16],ed[6][6],lut[720][3][243];
int A[6],H[64],wt[6],m[6],q,g,ac;
long long counts[2][4],nodes[2][3];
void test(){
 int h[6],full=0;
 for(int i=0;i<6;i++)if(!m[i])full|=1<<i;
 for(int i=0;i<6;i++){
   h[i]=H[A[i]];
   int j=q-m[i], e=wt[i]-g-m[i], cap=0;
   for(int a=0;a<6;a++)if(h[i]>>a&1)cap+=m[a];
   if(2*cap<j*(2*pc[h[i]]-3-g-4*e-m[i]))return;
 }
 counts[q-4][0]++;
 for(int i=0;i<6;i++){
   for(int a=0;a<6;a++)if(A[i]>>a&1)
     if(pc[h[i]&full&~H[A[i]^(1<<a)]]>=2)return;
 }
 counts[q-4][1]++;
 for(int i=0;i<6;i++)
   if(pc[h[i]&full]>=2*wt[i])return;
 counts[q-4][2]++;
 for(int i=0;i<6;i++){
   for(int l=(A[i]-1)&A[i];l;l=(l-1)&A[i])
     if(pc[h[i]&full&~H[l]]>=2*(wt[i]-pc[l]))return;
 }
 counts[q-4][3]++;
 if(counts[q-4][3]<=10){
   printf("q=%d ac=%d A:",q,ac);for(int x:A)printf(" %d",x);
   printf(" m:");for(int x:m)printf(" %d",x);printf(" per-column costs (missing mask:cost):");
   for(int s=0;s<63;s++)if(!(s&full)){
     int need=0;
     for(int i=0;i<6;i++)if(!(s>>i&1)){
       int k=m[i];for(int a=0;a<6;a++)if(A[i]>>a&1)k=min(k,m[a]);
       need=max(need,pc[h[i]&~s]+1-g-k-2*(wt[i]-g-m[i]));
     }
     printf(" %d:%d",s,need);
   }
   puts("");
 }
}
void search(int i){
 if(i==6){test();return;}
 for(m[i]=0;m[i]<=wt[i]-g;m[i]++)search(i+1);
}
int main(){
 for(int i=0;i<64;i++)pc[i]=__builtin_popcount(i);
 p3[0]=1;for(int e=0;e<15;e++)p3[e+1]=3*p3[e];
 int n=0;
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
   ei[n]=i;ej[n]=j;ed[i][j]=ed[j][i]=n++;
 }
 int p[]={0,1,2,3,4,5},pn=0;
 do{
   for(int k=0;k<3;k++)for(int x=0;x<243;x++){
     int y=x,res=0;
     for(int t=0;t<5;t++,y/=3)if(y%3){
       int a=p[ei[5*k+t]],b=p[ej[5*k+t]];
       res+=p3[ed[a][b]]*(a<b?y%3:3-y%3);
     } lut[pn][k][x]=res;
   }pn++;
 }while(next_permutation(p,p+6));
 vector<char> seen(p3[15]);vector<int> reps;
 for(int a=0;a<p3[15];a++)if(!seen[a]){
   reps.push_back(a);
   for(auto& L:lut)seen[L[0][a%243]+L[1][a/243%243]+L[2][a/(243*243)]]=1;
 }
 for(q=4;q<=5;q++){
   g=6-q;
   for(int a:reps){
     ac=a;
     fill(A,A+6,0);int y=a;
     for(int z=0;z<15;z++,y/=3){
       if(y%3==1)A[ei[z]]|=1<<ej[z];
       if(y%3==2)A[ej[z]]|=1<<ei[z];
     }
     for(int i=0;i<6;i++)wt[i]=pc[A[i]];
     if(*min_element(wt,wt+6)<g)continue;
     H[0]=0;
     for(int s=1;s<64;s++)H[s]=H[s&(s-1)]|A[__builtin_ctz(s)]|(s&-s);
     search(0);
   }
   printf("q=%d aggregate alone / single deletion / also all internal / all: ",q);
   for(auto x:counts[q-4])printf(" %lld",x);
   puts("");
 }
}
'''
with tempfile.TemporaryDirectory() as d:
    p=pathlib.Path(d)
    (p/'s.cpp').write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(p/'s.cpp'),"-o",str(p/'s')],check=True)
    subprocess.run([str(p/'s')],check=True)
```
