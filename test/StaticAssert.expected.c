/* krml header omitted for test repeatability */


#include "StaticAssert.h"

static_assert(1U < 2U, "a \"quoted\" \\ message");

int32_t main(void)
{
  return 0;
}

