// Sample application module checked by examples/verify-demo/contract_v1.law.
// Note: mentioning eval() inside a comment is ignored by Law's AST-aware lexer,
// whereas calling eval(...) in executable code fails closed.

export interface DebitResult {
  remaining: number;
  spent: number;
}

export function debitBalance(remaining: number, amount: number, approved: boolean): DebitResult {
  if (!approved || amount < 0 || amount > remaining) {
    return { remaining, spent: 0 };
  }
  return { remaining: remaining - amount, spent: amount };
}
