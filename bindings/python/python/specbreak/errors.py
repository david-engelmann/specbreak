from __future__ import annotations

import re


class SpecbreakError(Exception):
    """Base error for specbreak with CLI exit-code parity."""

    exit_code: int

    def __init__(self, message: str, exit_code: int = 2) -> None:
        super().__init__(message)
        self.exit_code = exit_code


class BrokenError(SpecbreakError):
    def __init__(self, message: str) -> None:
        super().__init__(message, exit_code=1)


class VerificationFailedError(SpecbreakError):
    def __init__(self, message: str) -> None:
        super().__init__(message, exit_code=1)


class MalformedInputError(SpecbreakError):
    def __init__(self, message: str) -> None:
        super().__init__(message, exit_code=2)


class PolicyRejectedError(SpecbreakError):
    def __init__(self, message: str) -> None:
        super().__init__(message, exit_code=2)


class SameFamilyError(SpecbreakError):
    def __init__(self, message: str) -> None:
        super().__init__(message, exit_code=2)


class JudgeUnavailableError(SpecbreakError):
    def __init__(self, message: str) -> None:
        super().__init__(message, exit_code=3)


class SubsetRejectedError(SpecbreakError):
    def __init__(self, message: str) -> None:
        super().__init__(message, exit_code=3)


class UsageError(SpecbreakError):
    def __init__(self, message: str) -> None:
        super().__init__(message, exit_code=64)


class MissingInputError(SpecbreakError):
    def __init__(self, message: str) -> None:
        super().__init__(message, exit_code=66)


_EXIT_PREFIX = re.compile(r"^\[exit:(\d+)\]\s*(.*)$", re.DOTALL)


def from_native_error(exc: BaseException) -> SpecbreakError:
    raw = str(exc)
    match = _EXIT_PREFIX.match(raw)
    if not match:
        return MalformedInputError(raw)
    code = int(match.group(1))
    msg = match.group(2)
    if code == 1:
        return VerificationFailedError(msg)
    if code == 2:
        if "same-family" in msg:
            return SameFamilyError(msg)
        if "policy" in msg or "sandbox" in msg:
            return PolicyRejectedError(msg)
        return MalformedInputError(msg)
    if code == 3:
        if "subset" in msg:
            return SubsetRejectedError(msg)
        return JudgeUnavailableError(msg)
    if code == 64:
        return UsageError(msg)
    if code == 66:
        return MissingInputError(msg)
    return SpecbreakError(msg, exit_code=code)
